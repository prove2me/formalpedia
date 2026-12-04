-- Prove2me | solution 1 for independentBoundedMeshLimitSquaredErrorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:28:24.643573+00:00
-- url     : https://prove2.me/submissions/b5968938-2d39-4156-9bcf-366e78593a02

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ → ℕ) (W : ∀ n : ℕ, Fin (k n) → Ω → ℝ)
    (hW : ∀ n i, Measurable (W n i))
    (hB : ∀ n i, ∀ᵐ w ∂P, 0 ≤ W n i w ∧ W n i w ≤ 1)
    (hI : ∀ n, Pairwise (fun i j : Fin (k n) => IndepFun (W n i) (W n j) P))
    (A : Ω → ℝ) (m : ℝ)
    (hA : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, W n i w) atTop (𝓝 (A w)))
    (hM : Tendsto (fun n => ∑ i, ∫ w, W n i w ∂P) atTop (𝓝 m))
    (hbound : ∀ n, (∑ i, ∫ w, W n i w ∂P) ≤ m) :
    (∫⁻ w, ENNReal.ofReal ((A w - m)^2) ∂P) ≤ ENNReal.ofReal m := by
  let U (n : ℕ) (w : Ω) := ∑ i, W n i w
  let M (n : ℕ) := ∑ i, ∫ w, W n i w ∂P
  have hWL (n : ℕ) (i : Fin (k n)) : MemLp (W n i) 2 P :=
    MemLp.of_bound (hW n i).aestronglyMeasurable 1
      ((hB n i).mono (fun w hw => by simpa [Real.norm_of_nonneg hw.1] using hw.2))
  have hUL (n : ℕ) : MemLp (U n) 2 P := by
    convert memLp_finsetSum Finset.univ (fun i _ => hWL n i) using 1
  have hMEq (n : ℕ) : (∫ w, U n w ∂P) = M n := by
    simpa [U,M] using (integral_finsetSum (μ := P) Finset.univ
      (fun i _ => (hWL n i).integrable (by norm_num)))
  have hVar (n : ℕ) (i : Fin (k n)) : variance (W n i) P ≤ ∫ w, W n i w ∂P := by
    rw [variance_eq_sub (hWL n i)]
    have hi := (hWL n i).integrable (by norm_num)
    have hS : ∫ w, (W n i w)^2 ∂P ≤ ∫ w, W n i w ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) hi
        ((hB n i).mono (fun w hw => by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]))
    exact (sub_le_self _ (sq_nonneg _)).trans hS
  have hFS (n : ℕ) : variance (U n) P ≤ M n := by
    have hv : variance (∑ i, W n i) P = ∑ i, variance (W n i) P :=
      IndepFun.variance_sum (fun i _ => hWL n i) (fun i _ j _ h => hI n h)
    have hu : (∑ i, W n i) = U n := by ext w; simp [U,Finset.sum_apply]
    rw [← hu,hv]
    exact Finset.sum_le_sum (fun i _ => hVar n i)
  let f (n : ℕ) (w : Ω) := ENNReal.ofReal ((U n w - M n)^2)
  have hf : ∀ n, AEMeasurable (f n) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (((hUL n).aemeasurable.sub_const _).pow_const _)
  have hF (n : ℕ) : (∫⁻ w, f n w ∂P) ≤ ENNReal.ofReal m := by
    have he := ofReal_variance (hUL n)
    rw [evariance_eq_lintegral_ofReal,hMEq] at he
    exact he ▸ (ENNReal.ofReal_le_ofReal ((hFS n).trans (hbound n)))
  have hAE : ∀ᵐ w ∂P, liminf (fun n => f n w) atTop = ENNReal.ofReal ((A w - m)^2) := by
    filter_upwards [hA] with w hw
    have hL : Tendsto (fun n => U n w - M n) atTop (𝓝 (A w - m)) := hw.sub hM
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.pow 2)).liminf_eq
  calc
    _ = ∫⁻ w, liminf (fun n => f n w) atTop ∂P := lintegral_congr_ae (hAE.mono (fun _ hw => hw.symm))
    _ ≤ liminf (fun n => ∫⁻ w, f n w ∂P) atTop := lintegral_liminf_le' hf
    _ ≤ _ := by
      rw [Filter.liminf_eq_iSup_iInf_of_nat]
      exact iSup_le (fun n => (iInf_le_of_le n (iInf_le_of_le le_rfl le_rfl)).trans (hF n))
