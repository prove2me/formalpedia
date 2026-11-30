-- Prove2me | solution 1 for GlobalTheory.ExpCount.pow_val_add_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:09.628477+00:00
-- url     : https://prove2.me/submissions/d923bba8-16ab-48e8-8e01-2d4266c5f84c

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.ExpCount
namespace GlobalTheory.ExpCount
theorem _root_.solution {M N : ℕ} [NeZero N] (Q : ZMod M) (hQ : Q ^ N = 1) (x : ZMod N) (n : ℕ) :
    Q ^ (x + (n : ZMod N)).val = Q ^ x.val * Q ^ n := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (x.val + n) N, pow_add, pow_mul, hQ, one_pow, mul_one]
end GlobalTheory.ExpCount
