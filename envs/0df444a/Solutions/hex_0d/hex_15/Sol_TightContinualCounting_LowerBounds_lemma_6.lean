-- Prove2me | solution 1 for TightContinualCounting.LowerBounds.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:27:55.745044+00:00
-- url     : https://prove2.me/submissions/d613522e-9bc5-48a0-9f97-ed848d0bd90b

import Mathlib
import Definitions.hex_f6.hex_9e.Def_TightContinualCounting_LowerBounds_sampling

open MeasureTheory TightContinualCounting.LowerBounds

theorem solution {n : ℕ} (hn : 1 ≤ n) {Y : Type*} [MeasurableSpace Y]
    (F : (Fin n → Bool) → Measure Y) (hF : ∀ x, IsProbabilityMeasure (F x)) :
    flippedJointLaw F = (uniformFinite (Fin n)).prod (averagedLaw F) := by
  have hinv : ∀ j : Fin n, Function.Involutive (fun x => TightContinualCounting.LowerBounds.flip x j) := by
    intro j x
    funext i
    simp only [TightContinualCounting.LowerBounds.flip]
    split_ifs <;> simp
  have hre : ∀ j : Fin n, ∑ x, (Measure.dirac j).prod (F (TightContinualCounting.LowerBounds.flip x j))
      = ∑ x, (Measure.dirac j).prod (F x) := fun j =>
    Fintype.sum_equiv (hinv j).toPerm _ _ (fun _ => rfl)
  have hcount : (Measure.count : Measure (Fin n)) = ∑ j, Measure.dirac j := by
    rw [← Measure.sum_fintype]; rfl
  unfold flippedJointLaw uniformFinite averagedLaw
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Finset.sum_comm]
  simp_rw [hre]
  rw [hcount, ← Measure.sum_fintype (fun j : Fin n => Measure.dirac j),
    ← Measure.sum_fintype F, Measure.prod_sum, Measure.sum_fintype, Fintype.sum_prod_type]
  rw [smul_smul, Fintype.card_fin, mul_comm,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
