-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.norm_coeffB_toB_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:04.851568+00:00
-- url     : https://prove2.me/submissions/c998b00d-0a70-4342-848d-435e0d5daaf4

import Mathlib
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Theorems.hex_d7.hex_04.Thm_GroundTheory_PAdicHodge_WittTilt_exists_toB_mul
import Theorems.hex_db.hex_39.Thm_GroundTheory_PAdicHodge_WittTilt_norm_zcoeff_incl_le_one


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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector Laurent Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝔸" => Localization.Away (p : AInf K p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (z : 𝔸) (n : ℤ) : ‖(teichLift K p).coeffB (toB K p z) n‖ ≤ 1 := by
  obtain ⟨M, x, h⟩ := exists_toB_mul z
  rw [TeichLift.coeffB_eq _ h]
  exact norm_zcoeff_incl_le_one x _
end GroundTheory.PAdicHodge.WittTilt
