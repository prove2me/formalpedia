-- Prove2me | solution 1 for PvsNP.derivative_tests_force_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:15:06.698315+00:00
-- url     : https://prove2.me/submissions/feb0c55d-8567-414d-b561-0af829c27179

import Mathlib

set_option autoImplicit false

private theorem sum_subsets_of_disjoint_union {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (left right : Finset I) (apart : Disjoint left right) (f : Finset I → R) :
    (∑ a ∈ left.powerset, ∑ b ∈ right.powerset, f (a ∪ b)) =
      ∑ t ∈ (left ∪ right).powerset, f t := by
  classical
  let assemble : Finset I × Finset I → Finset I := fun ab => ab.1 ∪ ab.2
  have image : (left.powerset ×ˢ right.powerset).image assemble = (left ∪ right).powerset := by
    ext t
    rw [Finset.powerset_union]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_sups, Finset.sup_eq_union]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, same⟩
      exact ⟨a, ha, b, hb, same⟩
    · rintro ⟨a, ha, b, hb, same⟩
      exact ⟨(a, b), ⟨ha, hb⟩, same⟩
  have unique : Set.InjOn assemble (↑(left.powerset ×ˢ right.powerset)) := by
    rintro ⟨a, b⟩ first ⟨c, d⟩ second eq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp first
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp second
    have aleft : a ⊆ left := Finset.mem_powerset.mp ha
    have cleft : c ⊆ left := Finset.mem_powerset.mp hc
    have bright : b ⊆ right := Finset.mem_powerset.mp hb
    have dright : d ⊆ right := Finset.mem_powerset.mp hd
    apply Prod.ext
    · have av : (a ∪ b) \ right = a := by
        ext i
        have sep : i ∈ left → i ∈ right → False := fun hl hr => Finset.disjoint_left.mp apart hl hr
        grind
      have cv : (c ∪ d) \ right = c := by
        ext i
        have sep : i ∈ left → i ∈ right → False := fun hl hr => Finset.disjoint_left.mp apart hl hr
        grind
      exact av.symm.trans ((congrArg (fun t : Finset I => t \ right) eq).trans cv)
    · have bv : (a ∪ b) ∩ right = b := by
        ext i
        have sep : i ∈ left → i ∈ right → False := fun hl hr => Finset.disjoint_left.mp apart hl hr
        grind
      have dv : (c ∪ d) ∩ right = d := by
        ext i
        have sep : i ∈ left → i ∈ right → False := fun hl hr => Finset.disjoint_left.mp apart hl hr
        grind
      exact bv.symm.trans ((congrArg (fun t : Finset I => t ∩ right) eq).trans dv)
  calc
    _ = ∑ ab ∈ left.powerset ×ˢ right.powerset, f (assemble ab) :=
      (Finset.sum_product _ _ (fun ab => f (assemble ab))).symm
    _ = _ := by rw [← image, Finset.sum_image unique]

theorem solution {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (f : Finset I → R) (degree : ℕ)
    (localTests : ∀ directions point : Finset I, directions.card = degree+1 →
      Disjoint point directions → (∑ offset ∈ directions.powerset, f (point ∪ offset)) = 0) :
    ∀ term : Finset I, degree < term.card → (∑ x ∈ term.powerset, f x) = 0 := by
  intro term large
  obtain ⟨directions, inside, card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt large)
  let rest := term \ directions
  have united : rest ∪ directions = term := Finset.sdiff_union_of_subset inside
  have apart : Disjoint rest directions :=
    Finset.disjoint_left.mpr (fun _ inRest inDirections => (Finset.mem_sdiff.mp inRest).2 inDirections)
  rw [← united, ← sum_subsets_of_disjoint_union rest directions apart f]
  apply Finset.sum_eq_zero
  intro point here
  exact localTests directions point card
    (apart.mono_left (Finset.mem_powerset.mp here))

#print axioms solution
