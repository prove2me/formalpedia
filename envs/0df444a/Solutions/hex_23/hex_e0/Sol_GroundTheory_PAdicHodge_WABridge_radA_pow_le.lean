-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.radA_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:50.337488+00:00
-- url     : https://prove2.me/submissions/2fcc5d12-98b9-4033-a37b-0e10dee881d7

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_a0.hex_c8.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_inv_p
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (N : ℕ) : radA p ^ N ≤ (p : ℝ) ^ (-(N : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_left₀ radA_pos.le radA_lt_inv_p.le N
end GroundTheory.PAdicHodge.WABridge
