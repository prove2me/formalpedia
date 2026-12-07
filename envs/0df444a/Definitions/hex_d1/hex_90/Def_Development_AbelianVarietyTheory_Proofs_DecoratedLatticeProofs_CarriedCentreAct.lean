-- Prove2me | Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CarriedCentreAct
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CarriedCentreAct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T20:52:38.757202+00:00
-- url     : https://prove2.me/theorems/d190e918-ea9f-5c1d-bfec-39d5d8a32493
-- title:
--   Carried Centre Act
-- statement:
--   Definitions and structural lemmas for Carried Centre Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CarriedCentreAct.lean

import Mathlib
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtDOmT
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
noncomputable section
namespace GlobalTheory.CenSob
open GlobalTheory.Chain.LiftReg GlobalTheory.Size
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
  (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
variable (ψ θ) in

def Carried (L : (GA D T → ℂ) → (GA D T → ℂ)) : Prop :=
  ∃ (Δ : (WO S T → ℂ) → (WO S T → ℂ)) (r : ℕ), Tame ψ θ LinearMap.id r Δ ∧
    ∀ f, IsThetaFunO ψ S T f → ∀ g w, L (fun h => om (g, h) f w) = fun h => om (g, h) (Δ f) w
end GlobalTheory.CenSob
end


