-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.a_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:51:32.570964+00:00
-- url     : https://prove2.me/submissions/8d520000-738c-4827-8e7a-e678e64a7990

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_2d.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_FiniteProjectionSingleSame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution {x y : A F} (h1 : p1 F x = p1 F y) (h2 : ∀ v, pv v x = pv v y) : x = y := Prod.ext h1 (FiniteAdeleRing.ext F h2)
end UpperTheory.ConvolutionTheory.R2
