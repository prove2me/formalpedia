-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.integral_sq_im_coeffC_mul_jointChaosBlockC
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:57:12.898525+00:00
-- url     : https://prove2.me/submissions/745fbc67-12c0-4e97-bc79-3a51986ec042

import Definitions.hex_c6.hex_31.Def_LevyStochCalc_Driver_JointChaosComplex_F000
import Definitions.hex_54.hex_69.Def_LevyStochCalc_Driver_JointChaosComplex_F001
import Theorems.hex_39.hex_3a.Thm_LevyStochCalc_Driver_LevyDriver_integral_coeffC_mul_jointChaosBlockC_mul
import Theorems.hex_a8.hex_36.Thm_LevyStochCalc_Driver_LevyDriver_integral_jointChaosBlockC_mul
namespace LevyStochCalc.Driver.LevyDriver
open MeasureTheory ProbabilityTheory LevyStochCalc.Probability LevyStochCalc.Poisson Finset
open scoped NNReal ENNReal
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
theorem _root_.solution (D : LevyDriver.{u, v, w} P d ν) (j : Fin d)
    {a b : ℝ≥0} (hab : a < b) {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≠ ⊤)
    {Q : Ω → ℂ} (hQ : StronglyMeasurable[D.filtration (a : ℝ)] Q) {Cb : ℝ}
    (hQb : ∀ ω, ‖Q ω‖ ≤ Cb) (c : ℕ × ℕ → ℂ) (e : ℕ) :
    ∫ ω, ((Q ω * jointChaosBlockC D j a b A c e ω).im) ^ 2 ∂P
      = ((∫ ω, ‖Q ω‖ ^ 2 ∂P) * ∫ ω, ‖jointChaosBlockC D j a b A c e ω‖ ^ 2 ∂P
          - ((∫ ω, Q ω ^ 2 ∂P) * ∫ ω, jointChaosBlockC D j a b A c e ω ^ 2 ∂P).re) / 2 := by
  classical
  have hm : (D.filtration (a : ℝ) : MeasurableSpace Ω) ≤ ‹MeasurableSpace Ω› := D.filtration.le _
  set C : Ω → ℂ := jointChaosBlockC D j a b A c e with hC
  have hC2 : MemLp C 2 P := D.memLp_two_jointChaosBlockC j hab.le hA hAν c e
  have hQn : StronglyMeasurable[D.filtration (a : ℝ)] (fun ω => ((‖Q ω‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_pow 2).comp continuous_norm)).comp_stronglyMeasurable hQ
  have hQnb : ∀ ω, ‖((‖Q ω‖ ^ 2 : ℝ) : ℂ)‖ ≤ Cb ^ 2 := by
    intro ω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQb ω) 2
  have hQs : StronglyMeasurable[D.filtration (a : ℝ)] (fun ω => Q ω ^ 2) := hQ.pow 2
  have hQsb : ∀ ω, ‖Q ω ^ 2‖ ≤ Cb ^ 2 := by
    intro ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQb ω) 2
  have h1 : ∫ ω, ‖Q ω * C ω‖ ^ 2 ∂P = (∫ ω, ‖Q ω‖ ^ 2 ∂P) * ∫ ω, ‖C ω‖ ^ 2 ∂P := by
    have hkey := D.integral_coeffC_mul_jointChaosBlockC_mul j hab hA hAν hQn hQnb c
      (fun p => (starRingEnd ℂ) (c p)) e e
    have hpt : ∀ ω : Ω, ((‖Q ω‖ ^ 2 : ℝ) : ℂ)
        * (jointChaosBlockC D j a b A c e ω
          * jointChaosBlockC D j a b A (fun p => (starRingEnd ℂ) (c p)) e ω)
        = ((‖Q ω * C ω‖ ^ 2 : ℝ) : ℂ) := by
      intro ω
      rw [← conj_jointChaosBlockC D j a b A c e ω, Complex.mul_conj', norm_mul, ← hC]
      push_cast
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal] at hkey
    have hCC := D.integral_jointChaosBlockC_mul j hab.le hA hAν c
      (fun p => (starRingEnd ℂ) (c p)) e e
    have hnorm := D.integral_norm_sq_jointChaosBlockC j hab.le hA hAν c e
    rw [if_pos rfl] at hCC
    have hCsum : ((∫ ω, ‖C ω‖ ^ 2 ∂P : ℝ) : ℂ)
        = ∑ p ∈ antidiagonal e, c p * (starRingEnd ℂ) (c p)
          * ((((p.1.factorial : ℝ) * ((b : ℝ) - (a : ℝ)) ^ p.1)
              * ((p.2.factorial : ℝ) * (((b : ℝ) - (a : ℝ)) * (ν A).toReal) ^ p.2) : ℝ) : ℂ) := by
      rw [hC, hnorm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.mul_conj']
      push_cast
      ring
    rw [if_pos rfl, ← hCsum, integral_complex_ofReal] at hkey
    exact_mod_cast hkey
  have h2 : ∫ ω, (Q ω * C ω) ^ 2 ∂P = (∫ ω, Q ω ^ 2 ∂P) * ∫ ω, C ω ^ 2 ∂P := by
    have hkey := D.integral_coeffC_mul_jointChaosBlockC_mul j hab hA hAν hQs hQsb c c e e
    have hpt : ∀ ω : Ω, Q ω ^ 2 * (jointChaosBlockC D j a b A c e ω
        * jointChaosBlockC D j a b A c e ω) = (Q ω * C ω) ^ 2 := by
      intro ω; rw [← hC]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hkey
    have hCC := D.integral_jointChaosBlockC_sq j hab.le hA hAν c e
    rw [hkey, if_pos rfl, hC, hCC]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => by rw [sq])
  have hnC : Integrable (fun ω => ‖C ω‖ ^ 2) P := (hC2.norm).integrable_sq
  have hiQC : Integrable (fun ω => ‖Q ω * C ω‖ ^ 2) P := by
    have : Integrable (fun ω => ‖Q ω‖ ^ 2 * ‖C ω‖ ^ 2) P :=
      hnC.bdd_mul (((continuous_norm.comp_stronglyMeasurable
          (hQ.mono hm)).pow 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hQb ω) 2)
    exact this.congr (Filter.Eventually.of_forall fun ω => by simp [mul_pow])
  have hCsq : Integrable (fun ω => C ω * C ω) P := hC2.integrable_mul hC2
  have hi2 : Integrable (fun ω => (Q ω * C ω) ^ 2) P := by
    have := hCsq.bdd_mul ((hQs.mono hm).aestronglyMeasurable)
      (Filter.Eventually.of_forall hQsb)
    exact this.congr (Filter.Eventually.of_forall fun ω => by simp [hC]; ring)
  have hre : Integrable (fun ω => ((Q ω * C ω) ^ 2).re) P := Complex.reCLM.integrable_comp hi2
  have hpt : ∀ ω : Ω, ((Q ω * C ω).im) ^ 2
      = (‖Q ω * C ω‖ ^ 2 - ((Q ω * C ω) ^ 2).re) / 2 := by
    intro ω
    have hz : ‖Q ω * C ω‖ ^ 2 = (Q ω * C ω).re ^ 2 + (Q ω * C ω).im ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    rw [hz]
    simp [pow_two, Complex.mul_re]
  have hrei : ∫ ω, ((Q ω * C ω) ^ 2).re ∂P = (∫ ω, (Q ω * C ω) ^ 2 ∂P).re :=
    Complex.reCLM.integral_comp_comm hi2
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_div,
    integral_sub hiQC hre, hrei, h1, h2]
end LevyStochCalc.Driver.LevyDriver
