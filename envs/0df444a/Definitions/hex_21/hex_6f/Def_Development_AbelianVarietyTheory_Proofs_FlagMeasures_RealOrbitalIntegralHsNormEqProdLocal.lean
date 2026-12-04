-- Prove2me | Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealOrbitalIntegralHsNormEqProdLocal
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealOrbitalIntegralHsNormEqProdLocal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:43:00.790855+00:00
-- url     : https://prove2.me/theorems/216f0ba0-e9ff-56d7-9958-055d1a931fbb
-- title:
--   Real Orbital Integral Hs Norm Eq Prod Local
-- statement:
--   Definitions and structural lemmas for Real Orbital Integral Hs Norm Eq Prod Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealOrbitalIntegralHsNormEqProdLocal.lean

import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotentStatement
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
def stG {n r : ℕ} (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (γ : Formalism.REAL.UJ ε) :
    Subgroup (Formalism.REAL.UJ ε) where
  carrier := StSet (NLoc ε e z) (NLoc ε e z') γ
  one_mem' := ⟨(Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z).one_mem, by
    have h : γ⁻¹ * 1 * γ = 1 := by group
    show γ⁻¹ * 1 * γ ∈ Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z'
    rw [h]; exact (Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z').one_mem⟩
  mul_mem' {a b} ha hb := ⟨(Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z).mul_mem ha.1 hb.1, by
    have := (Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z').mul_mem ha.2 hb.2
    have h : γ⁻¹ * (a * b) * γ = γ⁻¹ * a * γ * (γ⁻¹ * b * γ) := by group
    show γ⁻¹ * (a * b) * γ ∈ Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z'
    rw [h]; exact this⟩
  inv_mem' {a} ha := ⟨(Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z).inv_mem ha.1, by
    have := (Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z').inv_mem ha.2
    have h : γ⁻¹ * a⁻¹ * γ = (γ⁻¹ * a * γ)⁻¹ := by group
    show γ⁻¹ * a⁻¹ * γ ∈ Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.NG ε e z'
    rw [h]; exact this⟩
end GlobalTheory.OrbQuotProd
namespace GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
open scoped InnerProductSpace NNReal
end GlobalTheory.OrbQuotProd
namespace GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
open scoped InnerProductSpace NNReal
end GlobalTheory.OrbQuotProd
namespace GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
open scoped InnerProductSpace NNReal
end GlobalTheory.OrbQuotProd


