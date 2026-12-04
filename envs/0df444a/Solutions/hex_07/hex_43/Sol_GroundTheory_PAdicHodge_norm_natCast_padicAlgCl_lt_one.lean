-- Prove2me | solution 1 for GroundTheory.PAdicHodge.norm_natCast_padicAlgCl_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:01:42.7393+00:00
-- url     : https://prove2.me/submissions/cc43d9ff-dca8-49ff-992a-6516cbbe5dc4

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Theorems.hex_1a.hex_88.Thm_GroundTheory_PAdicHodge_norm_natCast_padicAlgCl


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K}
namespace GroundTheory.PAdicHodge
theorem _root_.solution : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_natCast_padicAlgCl hp.out.ne_zero, padicValNat_self, Nat.cast_one, zpow_neg, zpow_one]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
end GroundTheory.PAdicHodge
