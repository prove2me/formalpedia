-- Prove2me | solution 1 for GlobalTheory.PowEqOneValuation.val_one_sub_pow_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:23.834088+00:00
-- url     : https://prove2.me/submissions/97f35f9b-076c-4860-a674-5d057cccaad6

import Mathlib
import Definitions.hex_bb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPowEqOneOfValuationSubLtOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.PowEqOneValuation
namespace GlobalTheory.PowEqOneValuation
theorem _root_.solution {Ω Γ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) {u : Ω} (hu : v u = 1) (h : v (1 - u) < 1) (i : ℕ) :
    v (1 - u ^ i) < 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : 1 - u ^ (i + 1) = (1 - u) + u * (1 - u ^ i) := by ring
    rw [e]
    refine v.map_add_lt h ?_
    rw [map_mul, hu, one_mul]
    exact ih
end GlobalTheory.PowEqOneValuation
