-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.loads_sq_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:53:09.687354+00:00
-- url     : https://prove2.me/submissions/b1d52522-786f-42ba-b90c-068d85d67c1b

import Mathlib

set_option autoImplicit false

theorem solution (L p : ℕ) (hp : 0 < p) (U : Finset (ℤ × ℤ)) (π : ℤ → Fin L) :
    ((U.card : ℝ)) ^ 2 ≤ (L * p : ℝ) *
      ∑ i : Fin L, ∑ r ∈ Finset.range p,
        ((U.filter (fun x => π x.1 = i ∧ (x.1 + x.2) % (p : ℤ) = r)).card : ℝ) ^ 2 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  set d : Fin L × ℕ → ℝ := fun ir =>
    ((U.filter (fun x => π x.1 = ir.1 ∧ (x.1 + x.2) % (p : ℤ) = ir.2)).card : ℝ) with hd
  -- total
  have htot : ∑ ir ∈ (Finset.univ : Finset (Fin L)) ×ˢ Finset.range p, d ir = U.card := by
    have := Finset.card_eq_sum_card_fiberwise (s := U)
      (t := (Finset.univ : Finset (Fin L)) ×ˢ Finset.range p)
      (f := fun x => (π x.1, ((x.1 + x.2) % (p : ℤ)).toNat)) (fun x _ => by
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
        have h1 := Int.emod_lt_of_pos (x.1 + x.2) hp'
        have h0 := Int.emod_nonneg (x.1 + x.2) hp'.ne'
        show ((x.1 + x.2) % (p : ℤ)).toNat < p
        omega)
    rw [this]; push_cast
    refine Finset.sum_congr rfl (fun ir hir => ?_)
    simp only [hd]
    congr 2
    ext x
    simp only [Finset.mem_filter, Prod.ext_iff]
    have h0 := Int.emod_nonneg (x.1 + x.2) hp'.ne'
    constructor
    · rintro ⟨hx, h1, h2⟩; exact ⟨hx, h1, by omega⟩
    · rintro ⟨hx, h1, h2⟩; exact ⟨hx, h1, by omega⟩
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L)) ×ˢ Finset.range p)
    (f := d)
  rw [htot, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range,
    Finset.sum_product] at hcs
  push_cast at hcs
  exact hcs
