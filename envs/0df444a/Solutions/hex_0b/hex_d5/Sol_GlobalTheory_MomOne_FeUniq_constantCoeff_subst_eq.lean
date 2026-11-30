-- Prove2me | solution 1 for GlobalTheory.MomOne.FeUniq.constantCoeff_subst_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:07:58.321803+00:00
-- url     : https://prove2.me/submissions/7c19eb5c-0b1d-4cc6-84be-68859d7ef2c5

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
import Theorems.hex_53.hex_84.Thm_GlobalTheory_MomOne_FeUniq_subst_C_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.FeUniq
theorem _root_.solution {h : ℂ_[q]⟦X⟧} (hh0 : constantCoeff h = 0) (Q : ℂ_[q]⟦X⟧) :
    constantCoeff (PowerSeries.subst h Q : ℂ_[q]⟦X⟧) = constantCoeff Q := by
  have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hh0
  obtain ⟨Q', hQ'⟩ : (X : ℂ_[q]⟦X⟧) ∣ Q - C (constantCoeff Q) := X_dvd_iff.2 (by simp)
  have : Q = C (constantCoeff Q) + X * Q' := by rw [← hQ']; ring
  conv_lhs => rw [this, subst_add hs, subst_mul hs, subst_X hs]
  rw [subst_C_eq hs]
  simp [hh0]
end GlobalTheory.MomOne.FeUniq
