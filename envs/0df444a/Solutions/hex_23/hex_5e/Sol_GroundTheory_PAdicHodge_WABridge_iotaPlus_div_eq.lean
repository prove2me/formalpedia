-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.iotaPlus_div_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:09.67655+00:00
-- url     : https://prove2.me/submissions/b1f93b4d-2a6a-4a83-ae47-e4c488b7f1a1

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_c8.hex_97.Thm_GroundTheory_PAdicHodge_WABridge_iotaPlus_pInv_mul
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow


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
theorem _root_.solution {c : ACris ℂ_[p] p} {j : ℕ} {x : 𝔹}
    (h : (p : 𝔹) ^ j * x = ACris.iota ℂ_[p] p c) :
    iotaPlus ℂ_[p] p (algebraMap _ (BCrisPlus ℂ_[p] p) c * pInv p ^ j) = x := by
  rw [map_mul, map_pow, iotaPlus_algebraMap, ← h, mul_comm ((p : 𝔹) ^ j) x, mul_assoc, ← mul_pow,
    mul_comm (p : 𝔹), iotaPlus_pInv_mul, one_pow, mul_one]
end GroundTheory.PAdicHodge.WABridge
