-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.C.occursBasics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T02:19:15.182702+00:00
-- url     : https://prove2.me/submissions/04fbf45a-f876-49fb-88c8-14f9826d172f

import Definitions.hex_78.hex_54.Def_Development_WeilBound_CuspidalAdmissibility_OccursIff
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_1f.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursBasics
import Theorems.hex_c8.hex_0c.Thm_PositivityTheory_TfC_OccursBasics_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
namespace UpperTheory.ConvolutionTheory.C
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.C.OccursBasics := by
  exact PositivityTheory.TfC.OccursBasics_holds
end UpperTheory.ConvolutionTheory.C
