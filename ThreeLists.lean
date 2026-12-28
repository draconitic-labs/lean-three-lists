import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Quot
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.FixedPoints
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Three-element lists on a planar bipartite graph

We use the rotation-system definition of spherical embeddability.
A bipartite edge is listed once, black endpoint first. Vertices need
not be incident with an edge. Neither the vertex type nor the palette
needs to be finite.
-/

open Finset
open scoped Classical

namespace ThreeLists

variable {V C : Type*}

/-- Edge components. An isolated vertex has no edge in this quotient. -/
def Components (s : Finset (V × V)) :=
  Quot (fun e d : s => e.val.1 = d.val.1 ∨ e.val.2 = d.val.2)

/-- A full turn at each vertex, expressed as a cyclic order on its incident edges. -/
structure Rotation (s : Finset (V × V)) where
  black : Equiv.Perm s
  white : Equiv.Perm s
  atBlack : ∀ e d : s, (∃ n : ℕ, (black^[n]) e = d) ↔ e.val.1 = d.val.1
  atWhite : ∀ e d : s, (∃ n : ℕ, (white^[n]) e = d) ↔ e.val.2 = d.val.2

/-- One face step passes through both colours. -/
def Faces {s : Finset (V × V)} (r : Rotation s) :=
  Quot (fun e d : s => r.white (r.black e) = d)

/-- Planarity by genus zero on every finite edge subgraph. Each edge
component is on its own sphere, so its Euler characteristic is two. -/
def Planar (G : Set (V × V)) : Prop :=
  ∀ s : Finset (V × V), (↑s : Set (V × V)) ⊆ G → ∃ r : Rotation s,
    #(s.image Prod.fst) + #(s.image Prod.snd) + Nat.card (Faces r) =
      #s + 2 * Nat.card (Components s)

/-- If a permutation has no fixed points, each orbit supplies two distinct elements. -/
private theorem orbit_bound {α : Type*} [Finite α] (f : α → α)
    (h : ∀ x, f x ≠ x) :
    Nat.card (Quot (fun x y => f x = y)) * 2 ≤ Nat.card α := by
  let R := fun x y => f x = y
  let pick : Quot R × Bool → α := fun z => if z.2 then f z.1.out else z.1.out
  have back (q : Quot R) (b : Bool) : Quot.mk R (pick (q, b)) = q := by
    cases b
    · exact Quot.out_eq q
    · exact (Quot.sound (r := R) (a := q.out) (b := f q.out) rfl).symm.trans q.out_eq
  have hi : Function.Injective pick := by
    rintro ⟨p, a⟩ ⟨q, b⟩ e
    have ep : p = q := (back p a).symm.trans ((congrArg (Quot.mk R) e).trans (back q b))
    subst q
    cases a <;> cases b
    · rfl
    · exact False.elim (h p.out e.symm)
    · exact False.elim (h p.out e)
    · rfl
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have hc := Nat.card_le_card_of_injective pick hi
  rw [Nat.card_prod, hb] at hc
  exact hc

/-- A singleton face orbit would be an isolated edge. It suffices to
exclude leaves at the black ends. -/
private theorem face_bound {s : Finset (V × V)} (r : Rotation s)
    (hn : ∀ e : s, ∃ d : s, e.val.1 = d.val.1 ∧ e ≠ d) :
    Nat.card (Faces r) * 2 ≤ #s := by
  rw [← Nat.card_eq_finsetCard]
  refine orbit_bound (fun e => r.white (r.black e)) ?_
  intro e he
  have h₁ := (r.atBlack e (r.black e)).mp ⟨1, rfl⟩
  have h₂ := (r.atWhite (r.black e) e).mp ⟨1, he⟩
  have fix : r.black e = e := Subtype.ext (Prod.ext h₁.symm h₂)
  obtain ⟨d, hd, hne⟩ := hn e
  obtain ⟨n, en⟩ := (r.atBlack e d).mpr hd
  exact hne ((Function.iterate_fixed fix n).symm.trans en)

private theorem sparse {G : Set (V × V)} (hp : Planar G)
    (s : Finset (V × V)) (hs : (↑s : Set (V × V)) ⊆ G) :
    #s ≤ 2 * (#(s.image Prod.fst) + #(s.image Prod.snd)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : ∀ e : s, ∃ d : s, e.val.1 = d.val.1 ∧ e ≠ d
    · obtain ⟨r, hr⟩ := hp s hs
      have hf := face_bound r hn
      omega
    · obtain ⟨e, he⟩ := not_forall.mp hn
      let t := s.erase e.val
      have sub : t ⊆ s := erase_subset _ _
      have recBound := ih t (erase_ssubset e.property) (fun _ hx => hs (sub hx))
      have fstSub : t.image Prod.fst ⊆ s.image Prod.fst := image_subset_image sub
      have gap : e.val.1 ∉ t.image Prod.fst := by
        intro hm
        obtain ⟨d, hd, hde⟩ := mem_image.mp hm
        have hd' := mem_erase.mp hd
        exact he ⟨⟨d, hd'.2⟩, hde.symm, fun h => hd'.1 (congrArg Subtype.val h.symm)⟩
      have lt := card_lt_card ((ssubset_iff_of_subset fstSub).mpr
        ⟨e.val.1, mem_image_of_mem _ e.property, gap⟩)
      have le := card_le_card (image_subset_image (f := Prod.snd) sub)
      have ct : #t = #s - 1 := card_erase_of_mem e.property
      omega

/-- Assign each edge to one of two slots on one of its endpoints. -/
private theorem slots {G : Set (V × V)} (hp : Planar G)
    (side : V → Bool) (hsides : ∀ e ∈ G, side e.1 = true ∧ side e.2 = false)
    (s : Finset (V × V)) (hs : (↑s : Set (V × V)) ⊆ G) :
    ∃ f : s → V × Bool, Function.Injective f ∧
      ∀ e, (f e).1 = e.val.1 ∨ (f e).1 = e.val.2 := by
  let places := fun e : s => ({e.val.1, e.val.2} : Finset V) ×ˢ (univ : Finset Bool)
  have hall : ∀ u : Finset s, #u ≤ #(u.biUnion places) := by
    intro u
    let t := u.image (fun e => e.val)
    have sub : (↑t : Set (V × V)) ⊆ G := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := mem_image.mp hx
      exact hs e.property
    have ht : #t = #u := card_image_of_injective u Subtype.val_injective
    have dis : Disjoint (t.image Prod.fst) (t.image Prod.snd) := by
      refine disjoint_left.mpr ?_
      intro v h₁ h₂
      obtain ⟨e, he, ev⟩ := mem_image.mp h₁
      obtain ⟨d, hd, dv⟩ := mem_image.mp h₂
      have a := (hsides e (sub he)).1
      have b := (hsides d (sub hd)).2
      rw [ev] at a
      rw [dv, a] at b
      contradiction
    have cover : ((t.image Prod.fst ∪ t.image Prod.snd) ×ˢ (univ : Finset Bool))
        ⊆ u.biUnion places := by
      rintro ⟨v, b⟩ hv
      rcases mem_union.mp (mem_product.mp hv).1 with hl | hr
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨e, he, mem_product.mpr ⟨mem_insert_self _ _, mem_univ b⟩⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨e, he, mem_product.mpr
          ⟨mem_insert_of_mem (mem_singleton_self _), mem_univ b⟩⟩
    have bound := sparse hp t sub
    have cnt := card_le_card cover
    rw [card_product, card_union_of_disjoint dis, card_univ, Fintype.card_bool] at cnt
    omega
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' places).mp hall
  exact ⟨f, hf, fun e => by simpa [places] using hmem e⟩

/-- Direct each edge away from its assigned endpoint. -/
private theorem orient {G : Set (V × V)} (hp : Planar G)
    (side : V → Bool) (hsides : ∀ e ∈ G, side e.1 = true ∧ side e.2 = false)
    (s : Finset (V × V)) (hs : (↑s : Set (V × V)) ⊆ G) :
    ∃ N : V → Finset V, (∀ v, #(N v) ≤ 2) ∧
      (∀ v, ∀ w ∈ N v, side v ≠ side w) ∧
      ∀ e ∈ s, e.2 ∈ N e.1 ∨ e.1 ∈ N e.2 := by
  obtain ⟨f, hfi, hfe⟩ := slots hp side hsides s hs
  let tail := fun v => univ.filter (fun e : s => (f e).1 = v)
  let head := fun e : s => if (f e).1 = e.val.1 then e.val.2 else e.val.1
  let N := fun v => (tail v).image head
  refine ⟨N, ?_, ?_, ?_⟩
  · intro v
    have count : #(tail v) ≤ #(univ : Finset Bool) := by
      refine card_le_card_of_injOn (fun e => (f e).2) (fun _ _ => mem_univ _) ?_
      intro a ha b hb hab
      exact hfi (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab)
    rw [card_univ, Fintype.card_bool] at count
    exact card_image_le.trans count
  · intro v w hw
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have hv : (f e).1 = v := (mem_filter.mp he).2
    obtain ⟨h₁, h₂⟩ := hsides e.val (hs e.property)
    rw [← hv]
    by_cases h : (f e).1 = e.val.1
    · simp [head, h, h₁, h₂]
    · rw [show head e = e.val.1 from ite_eq_right h, (hfe e).resolve_left h, h₁, h₂]
      decide
  · intro e he
    let d : s := ⟨e, he⟩
    by_cases h : (f d).1 = d.val.1
    · exact Or.inl (mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_univ d, h⟩, ite_eq_left h⟩)
    · exact Or.inr (mem_image.mpr ⟨d, mem_filter.mpr
        ⟨mem_univ d, (hfe d).resolve_left h⟩, ite_eq_right h⟩)

/-- Inside any set W, take an independent set reached by an outgoing
edge from each omitted vertex of W. Two applications of avoidance give
a monotone operator. Use its fixed point on one side and its image
under avoidance on the other. -/
private theorem kernel (N : V → Finset V) (side : V → Bool)
    (hb : ∀ v, ∀ w ∈ N v, side v ≠ side w) (W : Set V) :
    ∃ K : Set V, ∀ v, v ∈ K ↔ v ∈ W ∧ ∀ w ∈ N v, w ∉ K := by
  let avoid := fun X : Set V => {v | v ∈ W ∧ ∀ w ∈ N v, w ∉ X}
  have rev : Antitone avoid := by
    intro A B h v hv
    exact ⟨hv.1, fun w hw hwA => hv.2 w hw (h hwA)⟩
  let T : Set V →o Set V := ⟨fun X => avoid (avoid X), fun _ _ h => rev (rev h)⟩
  let X := T.lfp
  have eq : avoid (avoid X) = X := T.map_lfp
  let K := {v | if side v then v ∈ X else v ∈ avoid X}
  refine ⟨K, fun v => ?_⟩
  change (if side v then v ∈ X else v ∈ avoid X) ↔ _
  cases h : side v with
  | false =>
    have next (w : V) (hw : w ∈ N v) : w ∈ K ↔ w ∈ X := by
      have hw' : side w = true := by
        cases ew : side w
        · exact False.elim (hb v w hw (h.trans ew.symm))
        · rfl
      simp [K, hw']
    change (v ∈ W ∧ ∀ w ∈ N v, w ∉ X) ↔ _
    exact and_congr_right fun _ => forall_congr' fun w =>
      forall_congr' fun hw => not_congr (next w hw).symm
  | true =>
    have next (w : V) (hw : w ∈ N v) : w ∈ K ↔ w ∈ avoid X := by
      have hw' : side w = false := by
        cases ew : side w
        · rfl
        · exact False.elim (hb v w hw (h.trans ew.symm))
      simp [K, hw']
    have hv : v ∈ X ↔ v ∈ W ∧ ∀ w ∈ N v, w ∉ avoid X :=
      Iff.of_eq (congrArg (fun S : Set V => v ∈ S) eq.symm)
    change v ∈ X ↔ _
    exact hv.trans (and_congr_right fun _ => forall_congr' fun w =>
      forall_congr' fun hw => not_congr (next w hw).symm)

/-- A colour goes to a kernel on the vertices that can use it. A vertex
that loses that colour also loses an outgoing neighbour. -/
private theorem colour (N : V → Finset V) (side : V → Bool)
    (hb : ∀ v, ∀ w ∈ N v, side v ≠ side w) (base : V → C)
    (s : Finset V) (L : V → Finset C)
    (hl : ∀ v ∈ s, #(N v ∩ s) < #(L v)) :
    ∃ g : V → C, (∀ v ∈ s, g v ∈ L v) ∧
      ∀ u ∈ s, ∀ v ∈ s, v ∈ N u → g u ≠ g v := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨base, by simp [h], by simp [h]⟩
    obtain ⟨c, hc⟩ := card_pos.mp (Nat.zero_lt_of_lt (hl x hx))
    obtain ⟨K, hk⟩ := kernel N side hb {v | v ∈ s ∧ c ∈ L v}
    have info {u : V} (h : u ∈ K) : (u ∈ s ∧ c ∈ L u) ∧ ∀ v ∈ N u, v ∉ K :=
      (hk u).mp h
    have sink {v : V} (hv : v ∈ s) (hc' : c ∈ L v) (ho : v ∉ K) :
        ∃ w ∈ N v, w ∈ K := by
      by_contra hn
      exact ho ((hk v).mpr ⟨⟨hv, hc'⟩, fun w hw hwk => hn ⟨w, hw, hwk⟩⟩)
    let t := s.filter (fun v => v ∉ K)
    have sub : t ⊆ s := filter_subset _ _
    have strict : t ⊂ s := by
      apply (ssubset_iff_of_subset sub).mpr
      by_cases h : x ∈ K
      · exact ⟨x, hx, fun hm => (mem_filter.mp hm).2 h⟩
      obtain ⟨w, _, hw⟩ := sink hx hc h
      exact ⟨w, (info hw).1.1, fun hm => (mem_filter.mp hm).2 hw⟩
    have residual : ∀ v ∈ t, #(N v ∩ t) < #((L v).erase c) := by
      intro v hv
      have old := hl v (sub hv)
      have small : N v ∩ t ⊆ N v ∩ s := by
        intro u hu
        exact mem_inter.mpr ⟨(mem_inter.mp hu).1, sub (mem_inter.mp hu).2⟩
      by_cases has : c ∈ L v
      · obtain ⟨w, hw, hwk⟩ := sink (sub hv) has (mem_filter.mp hv).2
        have drop := card_lt_card ((ssubset_iff_of_subset small).mpr
          ⟨w, mem_inter.mpr ⟨hw, (info hwk).1.1⟩,
            fun h => (mem_filter.mp (mem_inter.mp h).2).2 hwk⟩)
        rw [card_erase_of_mem has]
        omega
      · rw [erase_eq_of_notMem has]
        exact lt_of_le_of_lt (card_le_card small) old
    obtain ⟨g, hg, good⟩ := ih t strict (fun v => (L v).erase c) residual
    have gt {v : V} (hv : v ∈ s) (hn : v ∉ K) : g v ≠ c ∧ g v ∈ L v :=
      mem_erase.mp (hg v (mem_filter.mpr ⟨hv, hn⟩))
    refine ⟨fun v => if v ∈ K then c else g v, ?_, ?_⟩
    · intro v hv
      by_cases h : v ∈ K
      · simpa [h] using (info h).1.2
      · simpa [h] using (gt hv h).2
    · intro u hu v hv he
      by_cases a : u ∈ K
      · have b := (info a).2 v he
        simpa [a, b] using (gt hv b).1.symm
      by_cases b : v ∈ K
      · simpa [a, b] using (gt hu a).1
      simpa [a, b] using good u (mem_filter.mpr ⟨hu, a⟩) v (mem_filter.mpr ⟨hv, b⟩) he

/-- Erdős #630 (Alon and Tarsi). Every planar bipartite graph is
3-choosable. For each edge, the first endpoint is in the true class and
the second is in the false class. The lists may differ from vertex to
vertex and may have more than three colours. -/
theorem three_choosable (G : Set (V × V)) (hp : Planar G)
    (side : V → Bool) (hsides : ∀ e ∈ G, side e.1 = true ∧ side e.2 = false)
    (L : V → Finset C) (hl : ∀ v, 3 ≤ #(L v)) :
    ∃ g : V → C, (∀ v, g v ∈ L v) ∧ ∀ e ∈ G, g e.1 ≠ g e.2 := by
  have avail (v : V) : (L v).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hl v))
  let base : V → C := fun v => (avail v).choose
  have finite_case (s : Finset V) :
      ∃ g : (v : V) → ↥(L v), ∀ e ∈ G, e.1 ∈ s → e.2 ∈ s → (g e.1).val ≠ (g e.2).val := by
    let edges := (s ×ˢ s).filter (fun e => e ∈ G)
    have he : (↑edges : Set (V × V)) ⊆ G := fun _ h => (mem_filter.mp h).2
    obtain ⟨N, hN, hb, hor⟩ := orient hp side hsides edges he
    have enough (v : V) (_ : v ∈ s) : #(N v ∩ s) < #(L v) :=
      lt_of_le_of_lt ((card_le_card inter_subset_left).trans (hN v)) (hl v)
    obtain ⟨f, hf, good⟩ := colour N side hb base s L enough
    let g : (v : V) → ↥(L v) := fun v =>
      if h : v ∈ s then ⟨f v, hf v h⟩ else ⟨base v, (avail v).choose_spec⟩
    refine ⟨g, ?_⟩
    intro e hedge ha hb'
    have mem : e ∈ edges := mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb'⟩, hedge⟩
    simp only [g, dite_eq_left ha, dite_eq_left hb']
    rcases hor e mem with h | h
    · exact good e.1 ha e.2 hb' h
    · exact (good e.2 hb' e.1 ha h).symm
  let g := fun s => (finite_case s).choose
  obtain ⟨f, hf⟩ := Finset.rado_selection g
  refine ⟨fun v => (f v).val, fun v => (f v).property, ?_⟩
  intro e he
  obtain ⟨s, hsub, heq⟩ := hf {e.1, e.2}
  have ha : e.1 ∈ ({e.1, e.2} : Finset V) := mem_insert_self _ _
  have hb : e.2 ∈ ({e.1, e.2} : Finset V) := mem_insert_of_mem (mem_singleton_self _)
  change (f e.1).val ≠ (f e.2).val
  rw [heq e.1 ha, heq e.2 hb]
  exact (finite_case s).choose_spec e he (hsub ha) (hsub hb)

end ThreeLists

#print axioms ThreeLists.three_choosable
