-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Dat.mkE_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:51:13.868122+00:00
-- url     : https://prove2.me/submissions/dff71e72-a9a1-46ff-8d18-5660be4806cf

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E)
open UpperTheory.ConvolutionTheory.R2.Dat
namespace UpperTheory.ConvolutionTheory.R2.Dat
theorem _root_.solution {u t u' t' : A F} (h : D.mkE u t = D.mkE u' t') : u = u' ∧ t = t' := by
  have := congrArg D.co h
  rw [co_mkE, co_mkE] at this
  exact ⟨congrFun this 0, congrFun this 1⟩
end UpperTheory.ConvolutionTheory.R2.Dat
