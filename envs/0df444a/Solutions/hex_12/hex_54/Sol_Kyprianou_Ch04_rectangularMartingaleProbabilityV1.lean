-- Prove2me | solution 1 for Kyprianou.Ch04.rectangularMartingaleProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:13:26.9198+00:00
-- url     : https://prove2.me/submissions/58772973-7560-46de-80ee-b8dfe37c135e

import Theorems.hex_4d.hex_bf.Thm_Kyprianou_Ch04_doubleFiniteMartingaleMaximalV1
import Theorems.hex_f8.hex_fb.Thm_AvramDividend_Classical_avram_ga_a433_real_eLpNorm_two_as_lintegral_square
import Mathlib
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Two-stage Doob and Markov bound the probability of a large value on a finite rectangular martingale grid. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : Filtration ℕ inferInstance) (M : ℕ → ℕ → Ω → ℝ) (n m : ℕ)
    (hF : ∀ j ≤ n, Martingale (M j) F P) (hG : Martingale (fun j => M j m) G P)
    (δ : ℝ) (hδ : 0 < δ) :
    P {w | ∃ j ≤ n, ∃ i ≤ m, δ ≤ |M j i w|} ≤
      (16 * ∫⁻ w, (‖M n m w‖₊ : ENNReal)^2 ∂P) / ENNReal.ofReal (δ^2) := by
  let g : Ω → ℝ := fun w => (Finset.range (m+1)).sup'
    Finset.nonempty_range_add_one (fun i => (Finset.range (n+1)).sup'
      Finset.nonempty_range_add_one (fun j => |M j i w|))
  have hm : Measurable g := by
    dsimp [g]
    apply Finset.measurable_range_sup''
    intro i hi
    apply Finset.measurable_range_sup''
    intro j hj
    exact (((hF j hj).stronglyAdapted i).mono
      (F.le i)).measurable.abs
  have hn : eLpNorm g 2 P ≤ 4 * eLpNorm (M n m) 2 P :=
    Kyprianou.Ch04.doubleFiniteMartingaleMaximalV1 P F G M n m hF hG
  rw [AvramDividend.Classical.avram_ga_a433_real_eLpNorm_two_as_lintegral_square,
    AvramDividend.Classical.avram_ga_a433_real_eLpNorm_two_as_lintegral_square] at hn
  have hs := ENNReal.rpow_le_rpow hn (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul] at hs
  norm_num at hs
  have hsq (x : ℝ) : ENNReal.ofReal (x^2) = (‖x‖₊ : ENNReal)^2 := by
    rw [← sq_abs x, ENNReal.ofReal_pow (abs_nonneg x)]
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg x)]
    rw [← Real.nnnorm_abs x, Real.nnnorm_of_nonneg (abs_nonneg x)]
  have hsub : {w | ∃ j ≤ n, ∃ i ≤ m, δ ≤ |M j i w|} ⊆
      {w | ENNReal.ofReal (δ^2) ≤ (‖g w‖₊ : ENNReal)^2} := by
    rintro w ⟨j,hj,i,hi,h⟩
    have hj' := Finset.le_sup' (fun j => |M j i w|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hi' := Finset.le_sup' (fun i => (Finset.range (n+1)).sup'
      Finset.nonempty_range_add_one (fun j => |M j i w|))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hdg : δ ≤ g w := h.trans (hj'.trans hi')
    change ENNReal.ofReal (δ^2) ≤ _
    rw [← hsq]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hmarkov := meas_ge_le_lintegral_div (μ := P)
    ((ENNReal.measurable_ofReal.comp (hm.pow_const 2)).aemeasurable)
    (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hδ)) ENNReal.ofReal_ne_top
  simp only [Function.comp_apply,hsq] at hmarkov
  rw [hsq δ] at hsub ⊢
  refine (measure_mono hsub).trans (hmarkov.trans ?_)
  gcongr
