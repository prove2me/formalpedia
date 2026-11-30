-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CurveJ.sup_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:34:05.259208+00:00
-- url     : https://prove2.me/submissions/b9c2fe55-711d-40e9-ae80-5f532d49d597

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_5c.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnUncurryOfFrame
import Definitions.hex_15.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordSmooth
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Theorems.hex_6b.hex_14.Thm_GlobalTheory_CompanionTheory_CurveJ_norm_cls_sq
import Theorems.hex_2d.hex_ec.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_sum_eps
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_41.hex_53.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiff_eps
import Theorems.hex_91.hex_76.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_isOpen_dom
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_sum_eps
import Theorems.hex_05.hex_71.Thm_GlobalTheory_CompanionTheory_WaveK_Base_RwLinPf_rwLin
import Theorems.hex_e8.hex_18.Thm_GlobalTheory_CompanionTheory_WaveK_Base_RwLinPf_word_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CurveJ
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.WaveCp.Frame (eps contDiff_eps sum_eps isOpen_dom)
open GlobalTheory.CompanionTheory.WaveK.Base.RwLinPf (rwLin word_smooth)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CurveJ
theorem _root_.solution (hS : SobG) (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n))
    [μ.IsHaarMeasure] :
    ∃ (S : Finset (List (Bool × Fin n × Fin n))) (C : ℝ), ∀ (V : Type) [NormedAddCommGroup V]
      [InnerProductSpace ℂ V] [CompleteSpace V] (f : Mat n → V), Sob μ f → ∀ x ∈ GLs n,
        ‖f x‖ ≤ C * ∑ w ∈ S, ‖cls μ (Rw w f)‖ := by
  obtain ⟨S, r, C, h⟩ := hS n μ
  refine ⟨S, Real.sqrt |C|, fun V _ _ _ f hf x hx => ?_⟩
  have h0 := h V f hf.1 x hx
  have hw : ∀ w ∈ S, ∫ y in {y : G n | lg y.val ≤ r}, ‖Rw w f (x * y.val)‖ ^ 2 ∂μ ≤
      ‖cls μ (Rw w f)‖ ^ 2 := by
    intro w _
    set K := Rw w f with hK
    have hm : MemLp (fun y : G n => K y.val) 2 μ := hf.2 w
    have hφ : Integrable (fun y : G n => ‖K y.val‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hm.1).1 hm
    have hψ : Integrable (fun y : G n => ‖K (x * y.val)‖ ^ 2) μ :=
      hφ.comp_mul_left (GlobalTheory.CompanionTheory.RCalc.ByParts.toG hx)
    have e1 : ∫ y : G n, ‖K (x * y.val)‖ ^ 2 ∂μ = ∫ y : G n, ‖K y.val‖ ^ 2 ∂μ :=
      integral_mul_left_eq_self (fun y : G n => ‖K y.val‖ ^ 2) (GlobalTheory.CompanionTheory.RCalc.ByParts.toG hx)
    rw [norm_cls_sq hm, ← e1]
    exact setIntegral_le_integral hψ (Filter.Eventually.of_forall fun y => by positivity)
  have hI : ∀ w ∈ S, 0 ≤ ∫ y in {y : G n | lg y.val ≤ r}, ‖Rw w f (x * y.val)‖ ^ 2 ∂μ := fun w _ =>
    integral_nonneg fun y => by positivity
  have ha : ∀ w ∈ S, 0 ≤ ‖cls μ (Rw w f)‖ := fun w _ => norm_nonneg _
  have hsq : ∑ w ∈ S, ‖cls μ (Rw w f)‖ ^ 2 ≤ (∑ w ∈ S, ‖cls μ (Rw w f)‖) ^ 2 := by
    rw [sq (∑ w ∈ S, ‖cls μ (Rw w f)‖), Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw' => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum ha hw') (ha w hw')
  have h1 : ‖f x‖ ^ 2 ≤ |C| * (∑ w ∈ S, ‖cls μ (Rw w f)‖) ^ 2 := by
    calc ‖f x‖ ^ 2 ≤ C * ∑ w ∈ S, ∫ y in {y : G n | lg y.val ≤ r}, ‖Rw w f (x * y.val)‖ ^ 2 ∂μ := h0
      _ ≤ |C| * ∑ w ∈ S, ∫ y in {y : G n | lg y.val ≤ r}, ‖Rw w f (x * y.val)‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg hI)
      _ ≤ |C| * (∑ w ∈ S, ‖cls μ (Rw w f)‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hw).trans hsq) (abs_nonneg C)
  have h2 := Real.le_sqrt_of_sq_le h1
  rwa [Real.sqrt_mul (abs_nonneg C), Real.sqrt_sq (Finset.sum_nonneg ha)] at h2
end GlobalTheory.CompanionTheory.CurveJ
