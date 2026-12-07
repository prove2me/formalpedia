-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.W_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:50.860632+00:00
-- url     : https://prove2.me/submissions/2aba8513-e954-46c6-972b-da5ce5da4b33

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Theorems.hex_e2.hex_59.Thm_GlobalTheory_CompanionTheory_RankinHecke_exists_loc
import Theorems.hex_10.hex_3e.Thm_GlobalTheory_CompanionTheory_RankinHecke_locfn_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinHecke
theorem _root_.solution (hB0 : B0) {v : Pl} {n : ℕ} {ω' : (Qv v)ˣ →* ℂˣ} {φ : G2 → ℂ} {g : G2} {W : GL (Fin 2) (Qv v) → ℂ}
    (hW : LocFn v φ g W)
    (hbad : ∀ x d, GammaZeroLevelMembership n x d → ∀ h, IsLoc2 v x h → ∀ g, φ (g * h) = (ω' d : ℂ) * φ g) :
    ∀ x d, GammaZeroLevelMembership n x d → ∀ g', W (g' * x) = ((ω' d : ℂˣ) : ℂ) * W g' := by
  intro x d hd g'
  obtain ⟨h', a⟩ := exists_loc hB0 v g'
  obtain ⟨h, b⟩ := exists_loc hB0 v x
  rw [locfn_mul hW a b, hbad x d hd h b, hW g' h' a]
end GlobalTheory.CompanionTheory.RankinHecke
