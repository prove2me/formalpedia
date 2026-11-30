-- Prove2me | solution 1 for GlobalTheory.LthPowRed.not_both_nonunits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:12.488907+00:00
-- url     : https://prove2.me/submissions/61a1a6e4-8c53-4bfa-aad3-f7515b0d24ee

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial
namespace GlobalTheory.LthPowRed
theorem _root_.solution {F : Type} [Field F] (V : ValuationSubring F) {q l : ℕ} (hq : q.Prime)
    (hl : l.Prime) (hql : q ≠ l) (h1 : (q : F) ∈ V.nonunits) (h2 : (l : F) ∈ V.nonunits) : False := by
  have hcop : IsCoprime (q : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hl).2 hql)
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : F) * q + (b : F) * l = 1 := by
    have := congrArg (Int.cast : ℤ → F) hab; push_cast at this; exact this
  rw [ValuationSubring.mem_nonunits_iff] at h1 h2
  have ha : V.valuation (a : F) ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V a)
  have hb : V.valuation (b : F) ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V b)
  have : V.valuation ((a : F) * q + (b : F) * l) < 1 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) h1
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hb) h2
  rw [hab', map_one] at this
  exact lt_irrefl _ this
end GlobalTheory.LthPowRed
