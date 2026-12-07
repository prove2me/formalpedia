-- Prove2me | solution 1 for GlobalTheory.Chain.LiftReg.Tame.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:09.292613+00:00
-- url     : https://prove2.me/submissions/230c828a-acb3-400c-8d23-a1b31d8328d8

import Mathlib
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift
open scoped ENNReal NNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
variable {X : Type} [AddCommGroup X] [Module ℂ X] {j : X →ₗ[ℂ] (WO V W → ℂ)} {r r' : ℕ} {S S' : X → X}
namespace GlobalTheory.Chain.LiftReg
namespace Tame
theorem _root_.solution (h : Tame ψ θ j r S) (e : ∀ x, IsThetaFunO ψ V W (j x) → j (S' x) = j (S x)) : Tame ψ θ j r S' := by
  obtain ⟨hlev, c, hc⟩ := h
  refine ⟨fun U x hx => ?_, c, fun μ 𝓕 d x hx => ?_⟩
  · rw [e x hx.1]
    exact hlev U x hx
  · rw [e x hx]
    exact hc μ 𝓕 d x hx
end Tame
end GlobalTheory.Chain.LiftReg
