-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Dp.exSummand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:11:30.712134+00:00
-- url     : https://prove2.me/submissions/45c53415-b1d1-4a52-a2ba-8cc8ec410932

import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_41.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsClosure
import Definitions.hex_98.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClosureSummand
import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_84.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExSummand
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2d.hex_b0.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_isIrreducible_iff
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_aa.hex_96.Thm_GroundTheory_Automorphic_UnitaryRep_isIrreducible_iff
import Theorems.hex_05.hex_ff.Thm_UpperTheory_ConvolutionTheory_Dp_closureSummand
import Theorems.hex_58.hex_fb.Thm_UpperTheory_ConvolutionTheory_Dp_formsClosure
import Theorems.hex_78.hex_75.Thm_UpperTheory_ConvolutionTheory_Dp_formsIrr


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
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dp
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.Dp.ExSummand := by
  intro E _ _ _ n μ _ π V
  constructor
  · intro h
    refine ⟨h.carrier_eq ▸ inf_le_left, ?_⟩
    rw [h.carrier_eq, (formsIrr E n μ V h.summand).2.2.2]
  · rintro ⟨hc, rfl⟩
    obtain ⟨hne, hirr⟩ := (Cm.stab_carrier π).isIrreducible_iff.1 (Cm.isIrreducible_toModule π)
    exact ⟨closureSummand E n μ _ hc (Cm.stab_carrier π) hne hirr, (formsClosure E n μ _ hc (Cm.stab_carrier π)).symm⟩
end UpperTheory.ConvolutionTheory.Dp
