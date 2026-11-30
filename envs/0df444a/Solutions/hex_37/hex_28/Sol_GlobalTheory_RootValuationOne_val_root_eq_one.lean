-- Prove2me | solution 1 for GlobalTheory.RootValuationOne.val_root_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:43.713797+00:00
-- url     : https://prove2.me/submissions/f7eb429c-e385-4ace-a0a3-d3db19cc967d

import Mathlib
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRootEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootValuationOne
open Finset
namespace GlobalTheory.RootValuationOne
theorem _root_.solution {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {n : ℕ} (hn0 : n ≠ 0)
    {x : Ω} (hx : x ^ n = 1) : A.valuation x = 1 := by
  have h : A.valuation x ^ n = 1 := by rw [← map_pow, hx, map_one]
  rcases lt_trichotomy (A.valuation x) 1 with h' | h' | h'
  · exact absurd h (pow_lt_one₀ zero_le' h' hn0).ne
  · exact h'
  · exact absurd h (one_lt_pow₀ h' hn0).ne'
end GlobalTheory.RootValuationOne
