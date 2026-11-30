-- Prove2me | Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
-- name    : GroundTheory_PAdicHodge_LogMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:51:54.248696+00:00
-- url     : https://prove2.me/theorems/7dd8e125-2666-41d1-b333-1865ecceca4a
-- title:
--   Log Mul
-- statement:
--   Definitions and structural lemmas for Log Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open PowerSeries
section Formal
end Formal
section Nilpotent
variable {S : Type*} [CommRing S] [Algebra ℚ S]
theorem truncEval_pow_eq_zero {n : ℕ} {s : S} (hs : s ^ n = 0) {g : ℚ⟦X⟧}
    (hg : constantCoeff g = 0) : (truncEval s hs g) ^ n = 0 := by
  obtain ⟨h, rfl⟩ := X_dvd_iff.2 hg
  rw [← map_pow, mul_pow, map_mul, map_pow, truncEval_X, hs, zero_mul]
end Nilpotent
section Complete
variable {B : Type*} [CommRing B] [Algebra ℚ B] {I : Ideal B} [IsAdicComplete I B]
end Complete
end GroundTheory.PAdicHodge


