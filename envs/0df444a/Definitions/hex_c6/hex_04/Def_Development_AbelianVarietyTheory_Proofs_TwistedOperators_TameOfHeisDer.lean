-- Prove2me | Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:59:32.336734+00:00
-- url     : https://prove2.me/theorems/c604fde6-57cc-5b0c-9b65-7eb5a2d1af8b
-- title:
--   Tame Of Heis Der
-- statement:
--   Definitions and structural lemmas for Tame Of Heis Der, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TameOfHeisDer.lean

import Mathlib
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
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
namespace GlobalTheory.Chain.LiftReg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
section Tame
variable {X : Type} [AddCommGroup X] [Module ℂ X] {j : X →ₗ[ℂ] (WO V W → ℂ)} {r r' : ℕ} {S S' : X → X}
variable (ψ θ j r S) in

def Tame : Prop :=
  (∀ U x, j x ∈ thetaLevel ψ V W U → j (S x) ∈ thetaLevel ψ V W U) ∧
    ∃ c : ℝ≥0, ∀ μ 𝓕 d x, IsThetaFunO ψ V W (j x) → sobO ψ θ μ 𝓕 d (j (S x)) ≤ c * sobO ψ θ μ 𝓕 (d + r) (j x)
end Tame
variable (ψ V W) in

def coeB : BB ψ V W →ₗ[ℂ] (WO V W → ℂ) where
  toFun F := F.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D}
variable {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
end GlobalTheory.Chain.LiftReg
end


