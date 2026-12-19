-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Dr.exCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T02:19:00.786491+00:00
-- url     : https://prove2.me/submissions/929d050e-96fb-4038-9db2-3f91b2b72041

import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_35.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_CuspRegions_CarrierEq
import Definitions.hex_97.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_CuspRegions_ExCusp
import Theorems.hex_2d.hex_b0.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_isIrreducible_iff
import Theorems.hex_aa.hex_96.Thm_GroundTheory_Automorphic_UnitaryRep_isIrreducible_iff
import Theorems.hex_78.hex_75.Thm_UpperTheory_ConvolutionTheory_Dp_formsIrr
import Theorems.hex_68.hex_a5.Thm_UpperTheory_V_Cm_carrier_ofIrr
import Theorems.hex_c7.hex_fe.Thm_UpperTheory_V_Fb_carrier_ofIrr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dr
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.Dr.ExCusp := by
  intro E _ _ _ n μ _ V hV
  obtain ⟨hs, hne, hirr, -⟩ := formsIrr E n μ V hV
  refine ⟨Fb.ofIrr _ hs (hs.isIrreducible_iff.2 ⟨hne, hirr⟩), ⟨hV, Fb.carrier_ofIrr _ _ _⟩, fun π h => ?_⟩
  refine TR.CuspSub.ext ?_
  rw [← Fb.map_carrier π, h.carrier_eq]
  rfl
end UpperTheory.ConvolutionTheory.Dr
