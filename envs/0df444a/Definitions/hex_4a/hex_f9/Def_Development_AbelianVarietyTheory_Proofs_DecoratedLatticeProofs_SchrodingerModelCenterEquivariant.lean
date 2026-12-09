-- Prove2me | Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerModelCenterEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerModelCenterEquivariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T00:27:46.343874+00:00
-- url     : https://prove2.me/theorems/4af90180-03c3-543e-a0d4-710c417a1c8b
-- title:
--   Schrodinger Model Center Equivariant
-- statement:
--   Definitions and structural lemmas for Schrodinger Model Center Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchrodingerModelCenterEquivariant.lean

import Mathlib
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtDOmT
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerFunctionUnitaryLeviRadicalActions
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuous
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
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
namespace GlobalTheory.Core.Rk.SchCentre
open GlobalTheory.Core.Rk.SWLaw
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {χ : (AE D)ˣ →* Circle}
  {om : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)} {ν : Measure (WO A B)} {𝓨 : Set (WO A B)}
def Lifts (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D)
    (om : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)) (ν : Measure (WO A B)) (𝓨 : Set (WO A B))
    (O : (GA D B → ℂ) → GA D B → ℂ) : Prop :=
  ∃ L : (WO (dblSp A) B → ℂ) → WO (dblSp A) B → ℂ,
    (∀ f, IsThetaFunO ψ (dblSp A) B f → IsThetaFunO ψ (dblSp A) B (L f)) ∧
    (∀ f, IsThetaFunO ψ (dblSp A) B f → ∀ w, O (fun h => om (1, h) f w) = fun h => om (1, h) (L f) w) ∧
    (∀ f, IsThetaFunO ψ (dblSp A) B f → ∀ x,
      O (fun h => sch ψ A B ν 𝓨 (om (1, h) f) x) = fun h => sch ψ A B ν 𝓨 (om (1, h) (L f)) x)
section Closure
variable (hW : IsWeilDatumO ψ (dblSp A) B 1 χ om) (hν : IsCovolOne (ratL B A) ν 𝓨)
include hW hν
end Closure
section Mix
open GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift (dOmT)
variable {S T S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {χS χT : (AE D)ˣ →* Circle} {θ : InfFam D}
  {ω : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
end Mix
end GlobalTheory.Core.Rk.SchCentre
end


