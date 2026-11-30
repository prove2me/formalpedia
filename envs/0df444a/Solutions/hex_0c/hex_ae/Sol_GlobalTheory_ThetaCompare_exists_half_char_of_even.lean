-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.exists_half_char_of_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:14.069587+00:00
-- url     : https://prove2.me/submissions/0dabdc78-98da-4c63-ab80-76f1359959a7

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_dc.hex_06.Thm_GlobalTheory_eC_half_char_emod_two
import Theorems.hex_7b.hex_e2.Thm_GlobalTheory_exists_half_char_of_sign
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.ThetaCompare
variable {g : ℕ}
namespace GlobalTheory.ThetaCompare
theorem _root_.solution {χ : (Fin g → ℤ) → (Fin g → ℤ) → ℂ}
    (hadd : ∀ n m n' m', χ (n + n') (m + m') = χ n m * χ n' m') (h0 : χ 0 0 = 1)
    (hneg : ∀ n m, χ (-n) (-m) = χ n m) :
    ∃ a b : Fin g → ℝ, (∀ k, a k = 0 ∨ a k = 1 / 2) ∧ (∀ k, b k = 0 ∨ b k = 1 / 2) ∧
      ∀ n m, χ n m = eC (ofRealVec a ⬝ᵥ ofIntVec m - ofRealVec b ⬝ᵥ ofIntVec n) := by
  have hsgn : ∀ n m, χ n m = 1 ∨ χ n m = -1 := fun n m => by
    refine sq_eq_one_iff.1 ?_
    have := hadd n m (-n) (-m)
    rw [add_neg_cancel, add_neg_cancel, h0, hneg] at this
    rw [sq, ← this]
  obtain ⟨p, q, hpq⟩ := exists_half_char_of_sign hadd hsgn
  have half : ∀ k : ℤ, ((k % 2 : ℤ) : ℝ) / 2 = 0 ∨ ((k % 2 : ℤ) : ℝ) / 2 = 1 / 2 := fun k => by
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  exact ⟨_, _, fun i => half (p i), fun i => half (q i), fun n m => by rw [hpq, eC_half_char_emod_two]⟩
end GlobalTheory.ThetaCompare
