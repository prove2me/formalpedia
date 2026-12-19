-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.zDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T02:08:51.610173+00:00
-- url     : https://prove2.me/submissions/9443d764-c36c-4137-b7a8-400d4d0aa361

import Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
import Definitions.hex_53.hex_76.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureQuotient
import Definitions.hex_31.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ZDom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.ZDom := by
  intro E _ _
  refine ⟨normOneMeasure_normOneFundamentalDomain_lt_top E,
    measurableSet_normOneFundamentalDomain E, ?_⟩
  have hc : Continuous (fun z : ↥(IdeleGroup.normOneSubgroup E) =>
      ((z : IdeleGroup E) : (A E)ˣ)) := continuous_subtype_val
  refine ⟨_, (isCompact_closure_normOneFundamentalDomain E).image hc, ?_⟩
  intro z hz
  exact ⟨z, subset_closure hz, rfl⟩
end UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
