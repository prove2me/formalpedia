-- Prove2me | solution 1 for GlobalTheory.BadShare.card_primeFactors_pow_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:00:04.589114+00:00
-- url     : https://prove2.me/submissions/963337cf-380f-46b5-b2e5-1fdb463325e3

import Mathlib
import Definitions.hex_d2.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SamePartIffOfNeZero
import Definitions.hex_90.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassDivisorBoundStatement
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassUnionBoundsStatement
import Definitions.hex_35.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardIrreducibleSamePrimeToPartRootsLeStatement
import Definitions.hex_26.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassSamePartOneFactorLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
namespace GlobalTheory.BadShare
theorem _root_.solution {g d : ℕ} (hg : 2 ≤ g) (hd : 1 ≤ d) :
    ((g ^ d - 1).primeFactors.card : ℝ) ≤ d * Real.logb 2 g := by
  have hgd : 2 ≤ g ^ d := le_trans hg (Nat.le_self_pow (by omega) g)
  have hn0 : 0 < g ^ d - 1 := by omega
  have h2k : 2 ^ (g ^ d - 1).primeFactors.card ≤ g ^ d := by
    calc 2 ^ (g ^ d - 1).primeFactors.card ≤ ∏ p ∈ (g ^ d - 1).primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ g ^ d - 1 := Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd _)
      _ ≤ g ^ d := Nat.sub_le _ _
  have hreal : (2 : ℝ) ^ (((g ^ d - 1).primeFactors.card : ℕ) : ℝ) ≤ (g : ℝ) ^ d := by
    rw [Real.rpow_natCast]
    exact_mod_cast h2k
  have hgpos : (0 : ℝ) < (g : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < g)) d
  have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hgpos).mpr hreal
  rwa [Real.logb_pow] at this
end GlobalTheory.BadShare
