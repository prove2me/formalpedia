-- Prove2me | solution 1 for GlobalTheory.Chain.LiftReg.tame_of_heisDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:36.549524+00:00
-- url     : https://prove2.me/submissions/efbabaea-94da-42bf-bc71-548f3f6bd36c

import Mathlib
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
import Theorems.hex_f7.hex_d9.Thm_GlobalTheory_Size_dRho_mem_thetaLevel
import Theorems.hex_ed.hex_67.Thm_GlobalTheory_Size_sobO_heisDer_le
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
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (a : D.what₂.Tau × Fin W.rank × Fin V.rank × Bool)
    (e : ∀ x, IsThetaFunO ψ V W (j x) → j (S x) = heisDer ψ θ a (j x)) : Tame ψ θ j 1 S := by
  refine ⟨fun U x hx => ?_, 1, fun μ 𝓕 d x hx => ?_⟩
  · rw [e x hx.1]
    exact dRho_mem_thetaLevel hψ hθ hx a.1 _
  · rw [e x hx, ENNReal.coe_one, one_mul]
    exact sobO_heisDer_le d a
end GlobalTheory.Chain.LiftReg
