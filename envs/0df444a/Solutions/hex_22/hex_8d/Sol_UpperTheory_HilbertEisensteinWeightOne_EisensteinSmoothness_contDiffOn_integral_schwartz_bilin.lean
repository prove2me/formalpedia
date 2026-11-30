-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.contDiffOn_integral_schwartz_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:35:11.632151+00:00
-- url     : https://prove2.me/submissions/e725549c-6ca5-43aa-9692-20df22b92859

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
import Theorems.hex_f0.hex_49.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_natCast_le_infty
import Theorems.hex_d4.hex_2d.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_natCast_lt_infty
import Theorems.hex_58.hex_6f.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_contDiff_bil
import Theorems.hex_6d.hex_75.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_continuous_bilD_left
import Theorems.hex_a2.hex_21.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_exists_bound_bilD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) {U : Set X} (hU : IsOpen U) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x ∈ U, ∀ v, c * ‖v‖ ≤ ‖B v x‖)
    {κ : α → ℂ} {w : α → V} (hκ : AEStronglyMeasurable κ μ) (hw : AEStronglyMeasurable w μ)
    {k : ℕ} (hint : Integrable (fun a => ‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) μ)
include hU hc hB hκ hw hint
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution :
    ContDiffOn ℝ ∞ (fun x => ∫ a, κ a * Ψ (B (w a) x) ∂μ) U := by
  classical
  choose C hC0 hC using fun m => exists_bound_bilD Ψ B hc hB m k
  have hmeas : ∀ m x, AEStronglyMeasurable (fun a => κ a • bilD Ψ B m (w a) x) μ := fun m x =>
    hκ.smul ((continuous_bilD_left Ψ B m x).comp_aestronglyMeasurable hw)
  have hbd : ∀ m, ∀ x ∈ U, ∀ a, ‖κ a • bilD Ψ B m (w a) x‖ ≤
      C m * (‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) := by
    intro m x hx a
    rw [norm_smul]
    calc ‖κ a‖ * ‖bilD Ψ B m (w a) x‖ ≤ ‖κ a‖ * (C m * ((1 + ‖w a‖) ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left (hC m x hx (w a)) (norm_nonneg _)
      _ = C m * (‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) := by ring
  have hint' : ∀ m, ∀ x ∈ U, Integrable (fun a => κ a • bilD Ψ B m (w a) x) μ := fun m x hx =>
    (hint.const_mul (C m)).mono' (hmeas m x) (ae_of_all _ (hbd m x hx))
  let p : X → FormalMultilinearSeries ℝ X ℂ := fun x m => ∫ a, κ a • bilD Ψ B m (w a) x ∂μ
  have hTay : HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => ∫ a, κ a * Ψ (B (w a) x) ∂μ) p U := by
    refine ⟨fun x hx => ?_, fun m _ x hx => ?_, fun m _ => ?_⟩
    · show (∫ a, κ a • bilD Ψ B 0 (w a) x ∂μ) 0 = _
      rw [ContinuousMultilinearMap.integral_apply (hint' 0 x hx)]
      simp [bilD]
    · let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) ℂ
      have hL : (p x m.succ).curryLeft = ∫ a, L (κ a • bilD Ψ B (m + 1) (w a) x) ∂μ :=
        (L.toContinuousLinearEquiv.integral_comp_comm (μ := μ)
          (fun a => κ a • bilD Ψ B (m + 1) (w a) x)).symm
      rw [hL]
      show HasFDerivWithinAt (fun y => ∫ a, κ a • bilD Ψ B m (w a) y ∂μ) _ U x
      refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y a => κ a • bilD Ψ B m (w a) y)
        (F' := fun y a => L (κ a • bilD Ψ B (m + 1) (w a) y)) (hU.mem_nhds hx)
        (Filter.Eventually.of_forall fun y => hmeas m y) (hint' m x hx)
        (L.continuous.comp_aestronglyMeasurable (hmeas (m + 1) x)) ?_
        (hint.const_mul (C (m + 1))) ?_).hasFDerivWithinAt
      · exact ae_of_all _ fun a y hy => by rw [L.norm_map]; exact hbd (m + 1) y hy a
      · refine ae_of_all _ fun a y _ => ?_
        have h := ((contDiff_bil Ψ B (w a)).ftaylorSeries).fderiv m (natCast_lt_infty m) y
        have h2 := h.const_smul (κ a)
        have e : L (κ a • bilD Ψ B (m + 1) (w a) y) =
            κ a • (ftaylorSeries ℝ (fun x => Ψ (B (w a) x)) y m.succ).curryLeft := by
          ext v u
          simp [L, bilD, ftaylorSeries]
        rw [e]
        exact h2
    · exact continuousOn_of_dominated (fun x _ => hmeas m x) (fun x hx => ae_of_all _ (hbd m x hx))
        (hint.const_mul (C m)) (ae_of_all _ fun a => by
          have hc1 : Continuous fun y => bilD Ψ B m (w a) y :=
            (contDiff_bil Ψ B (w a)).continuous_iteratedFDeriv (natCast_le_infty m)
          exact (hc1.const_smul (κ a)).continuousOn)
  exact hTay.contDiffOn
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
