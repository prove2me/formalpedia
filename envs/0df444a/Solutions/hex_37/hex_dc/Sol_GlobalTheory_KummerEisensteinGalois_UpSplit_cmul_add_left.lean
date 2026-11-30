-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:59:15.875105+00:00
-- url     : https://prove2.me/submissions/517dac36-16a8-4052-87dd-ac1cd3c3e842

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UpSplit
theorem _root_.solution (f g h : ℕ → K) (n : ℕ) : cmul (f + g) h n = cmul f h n + cmul g h n := by
  simp [cmul, add_mul, sum_add_distrib]
end GlobalTheory.KummerEisensteinGalois.UpSplit
