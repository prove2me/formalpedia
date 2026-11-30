-- Prove2me | solution 1 for GlobalTheory.NormSystemVanishing.unit_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:53.064801+00:00
-- url     : https://prove2.me/submissions/e2ca6af5-9641-409d-b90e-2f400387b03a

import Mathlib
import Definitions.hex_01.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormCompatibleSystemFrobeniusEqZero
import Theorems.hex_67.hex_ec.Thm_GlobalTheory_NormSystemVanishing_totient_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.NormSystemVanishing
namespace GlobalTheory.NormSystemVanishing
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] (n s : ℕ) (h : n ≤ s)
    (v : (ZMod (l ^ n))ˣ) : v ^ ((l - 1) * l ^ s) = 1 := by
  obtain ⟨d, hd⟩ := totient_dvd l n s h
  rw [hd, pow_mul, ZMod.pow_totient, one_pow]
end GlobalTheory.NormSystemVanishing
