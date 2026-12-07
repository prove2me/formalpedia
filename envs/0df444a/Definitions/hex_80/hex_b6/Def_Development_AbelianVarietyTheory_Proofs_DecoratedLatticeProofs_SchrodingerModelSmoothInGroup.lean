-- Prove2me | Definitions.hex_80.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerModelSmoothInGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerModelSmoothInGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:09:39.015865+00:00
-- url     : https://prove2.me/theorems/80b6aa51-0414-50bd-9332-3c885f820210
-- title:
--   Schrodinger Model Smooth In Group
-- statement:
--   Definitions and structural lemmas for Schrodinger Model Smooth In Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchrodingerModelSmoothInGroup.lean

import Mathlib
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtDOmT
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionIntegrableAndContinuous
import Definitions.hex_9b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerFunctionLinearThetaFunctions
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MeanPair
import Definitions.hex_6b.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__RegularisingElement_c4d0484ca0a42e44
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_a1.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentitySchrodinger_d294fa2642a8bb3e
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Core.Rk.SchCen
open GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift (dOmS)
open Filter Topology
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
  (θ : InfFam D)
def Adapted (L : (WO S T → ℂ) → ℂ) : Prop :=
  (∀ f f', IsThetaFunO ψ S T f → IsThetaFunO ψ S T f' → L (f + f') = L f + L f') ∧
  (∀ (c : ℂ) f, IsThetaFunO ψ S T f → L (c • f) = c * L f) ∧
  ∀ f, IsThetaFunO ψ S T f → ∀ τ, ∀ X ∈ lieAt S τ, ∀ g,
    HasDerivAt (fun t : ℝ => L (om (g * oneP θ S τ X t, 1) f)) (L (om (g, 1) (dOmS θ om τ X f))) 0
def Induced (R : (GA D S → ℂ) → (GA D S → ℂ)) : Prop :=
  ∀ f, IsThetaFunO ψ S T f → ∃ f', IsThetaFunO ψ S T f' ∧
    ∀ L, Adapted ψ om θ L → R (fun g => L (om (g, 1) f)) = fun g => L (om (g, 1) f')
variable {ψ om θ} {χS χT : (AE D)ˣ →* Circle}
section Mix
variable {S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
variable {μ : Measure (Mx D T.rank ρ)} {𝓕 : Set (Mx D T.rank ρ)}
end Mix
end GlobalTheory.Core.Rk.SchCen
end


