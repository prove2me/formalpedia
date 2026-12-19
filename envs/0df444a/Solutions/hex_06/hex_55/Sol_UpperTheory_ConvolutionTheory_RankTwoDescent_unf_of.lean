-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.unf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:41:15.046378+00:00
-- url     : https://prove2.me/submissions/b9710809-c5ec-4ba7-b891-702e284df520

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCoveringLintegralEqConstMulHaar
import Definitions.hex_43.hex_7d.Def_Development_AutomorphicArithmetic_WhittakerHecke_UnfoldedIntegrandMeasurableIntegrableOfReGtFour
import Definitions.hex_d1.hex_40.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralTsumIdeleCoveringEqConstMul
import Definitions.hex_88.hex_8e.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralUnfoldedIntegrandEqZetaIntegral
import Definitions.hex_af.hex_c9.Def_Development_AutomorphicArithmetic_WhittakerHecke_SetIntegralRestrictMulThetaKernelEqUnfolded
import Definitions.hex_9d.hex_81.Def_Development_AutomorphicArithmetic_WhittakerHecke_TsumUnfoldedIntegrandIdeleCoveringEqExpMul
import Definitions.hex_c7.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_UnfOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9d.hex_14.Thm_UpperTheory_ideleCovering_lintegral_eq_const_mul_haar
import Theorems.hex_9e.hex_31.Thm_UpperTheory_integral_tsum_ideleCovering_eq_const_mul
import Theorems.hex_0e.hex_72.Thm_UpperTheory_integral_unfoldedIntegrand_eq_zetaIntegral
import Theorems.hex_75.hex_65.Thm_UpperTheory_setIntegral_restrict_mul_thetaKernel_eq_unfolded
import Theorems.hex_65.hex_4f.Thm_UpperTheory_tsum_unfoldedIntegrand_ideleCovering_eq_exp_mul
import Theorems.hex_b9.hex_7e.Thm_UpperTheory_unfoldedIntegrand_measurable_integrable_of_re_gt_four


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.ConvolutionTheory.RankTwoDescent
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
theorem _root_.solution :
    Unf := by
  intro E _ _ _ D P ω χ hC hω hχ M U
  haveI := M.prob
  haveI := U.prob
  obtain ⟨c, hc0, hc⟩ := UpperTheory.ideleCovering_lintegral_eq_const_mul_haar U
  refine ⟨(c : ℂ), by exact_mod_cast hc0, ?_⟩
  intro φ hA Φ hΦ s hs
  obtain ⟨hm, hI⟩ := UpperTheory.unfoldedIntegrand_measurable_integrable_of_re_gt_four E D ω χ φ hA hω hχ M Φ hΦ s hs
  obtain ⟨hsum, heq⟩ := UpperTheory.integral_tsum_ideleCovering_eq_const_mul U c hc M.κ (Un.Hh D χ φ Φ s) hm hI
  rw [← UpperTheory.integral_unfoldedIntegrand_eq_zetaIntegral E D χ φ M Φ s hI, ← heq]
  unfold Zs Ir
  refine integral_congr_ae ?_
  have hUU : ∀ᵐ u ∂U.υ, u ∈ UU := mem_ae_iff.2 U.supp
  filter_upwards [hsum] with t ht
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ht, hUU] with u hu huU
  rw [UpperTheory.setIntegral_restrict_mul_thetaKernel_eq_unfolded E D ω φ hA M Φ hΦ t u huU, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hu] with p hp
  exact UpperTheory.tsum_unfoldedIntegrand_ideleCovering_eq_exp_mul E D ω χ φ hA hχ Φ s t u huU p hp
end UpperTheory.ConvolutionTheory.RankTwoDescent
