-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.C.opsEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:26.865252+00:00
-- url     : https://prove2.me/submissions/fef6b0cc-7ffb-44f9-80f4-1d1a34d00b5b

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_5f.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ChirpQ
import Definitions.hex_96.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_FtBasic
import Definitions.hex_10.hex_22.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_MapMulInvEqOne
import Definitions.hex_fc.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ContinuousQuaternaryFormLeft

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
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C
namespace UpperTheory.ConvolutionTheory.R2.C
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (δ : F) (η : (A F)ˣ →* ℂˣ), δ ≠ 0 → Nonempty (Ops δ η) := by
  intro F _ _ δ η hδ
  exact ⟨{ N := opN δ, M := opM η, W := opW δ hδ
           N_apply := fun _ _ _ => rfl
           M_apply := fun _ _ _ => rfl
           W_apply := fun _ _ => rfl }⟩
end UpperTheory.ConvolutionTheory.R2.C
