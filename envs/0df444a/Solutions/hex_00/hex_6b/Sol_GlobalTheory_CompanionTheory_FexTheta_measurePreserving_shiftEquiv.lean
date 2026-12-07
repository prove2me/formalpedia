-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.measurePreserving_shiftEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:38.876363+00:00
-- url     : https://prove2.me/submissions/3ff5167c-b78a-423b-b609-a48bfe2cf68b

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
import Theorems.hex_f7.hex_0f.Thm_GlobalTheory_CompanionTheory_FexTheta_measurePreserving_mulLeft_unQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta
namespace GlobalTheory.CompanionTheory.FexTheta
theorem _root_.solution (Sv : Finset Pl) (e : ∀ v : Pl, (Qv v)ˣ) (he : ∀ v, e v ∈ unQ v) :
    MeasurePreserving (shiftEquiv Sv e) (muU Sv) (muU Sv) := by
  have h := measurePreserving_pi (fun v : Sv => (multHaar (Qv v.1)).restrict (unQ v.1))
    (fun v : Sv => (multHaar (Qv v.1)).restrict (unQ v.1))
    (f := fun v : Sv => (MeasurableEquiv.mulLeft (e v.1) : (Qv v.1)ˣ → (Qv v.1)ˣ))
    fun v => measurePreserving_mulLeft_unQ v.1 (e v.1) (he v.1)
  exact h
end GlobalTheory.CompanionTheory.FexTheta
