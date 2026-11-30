-- Prove2me | solution 1 for GlobalTheory.Diag.PG.TopsCoset.succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:09:02.255926+00:00
-- url     : https://prove2.me/submissions/ca9b3aa8-ec23-4ae3-b869-9afa28ce051f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable (D : D7)
namespace GlobalTheory.Diag.PG
namespace TopsCoset
theorem _root_.solution {R : Ranks} {H : Host R} {J : ℕ} (h : TopsCoset H J) (hm : 2 * R.m ≤ 2 ^ R.e) : J + 1 ≤ R.e := by
  have h1 : 2 ^ (J + 1) ≤ 2 ^ R.e := by
    have := h.hi
    rw [pow_succ]; omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
end TopsCoset
end GlobalTheory.Diag.PG
