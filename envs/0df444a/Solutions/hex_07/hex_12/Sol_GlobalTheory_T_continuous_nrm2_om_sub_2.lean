-- Prove2me | solution 2 for GlobalTheory.T.continuous_nrm2_om_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:39:51.673729+00:00
-- url     : https://prove2.me/submissions/deedf06f-c1d0-4aba-bb0c-ce63955ef13e

import Mathlib
import Definitions.hex_c6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousMeanSquareNormWeilRepSub
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_0c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousMeanSquareNormWeilRepSubStatement
import Theorems.hex_82.hex_d4.Thm_GlobalTheory_WeilNormCont_continuous_meanSquareNorm_weilRep_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : OmT S T) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsWeilDatumO ψ S T χS χT om → IsCovolOne (ratL T S) μ 𝓕 → ∀ f₁ f₂ : WO S T → ℂ, IsThetaFunO ψ S T f₁ → IsThetaFunO ψ S T f₂ → Continuous fun p : GA D S × GA D T => nrm2 μ 𝓕 (om p f₁ - f₂) := by
  first | exact @GlobalTheory.WeilNormCont.continuous_meanSquareNorm_weilRep_sub | exact GlobalTheory.WeilNormCont.continuous_meanSquareNorm_weilRep_sub | (intros; apply GlobalTheory.WeilNormCont.continuous_meanSquareNorm_weilRep_sub <;> assumption)
end _root_.GlobalTheory.T
