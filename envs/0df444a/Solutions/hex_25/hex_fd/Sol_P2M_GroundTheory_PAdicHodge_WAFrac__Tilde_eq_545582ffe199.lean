-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_WAFrac__Tilde_eq_545582ffe199
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:04:20.104242+00:00
-- url     : https://prove2.me/submissions/cd03cc0f-d526-41e5-af9f-1dff5e1f4b43

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_9b.hex_84.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_algebraMap___mem_Econ_e50aaa839a7f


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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution : (𝓣).πTilde = (p : (𝓣).RobbaTilde) := by
  have e : (⟨algebraMap (WC p) (𝓣).B (𝓣).π, (𝓣).Econ_le_Edag ⟨1 / 2, by norm_num, by norm_num⟩
      ((𝓣).algebraMap_π_mem_Econ _)⟩ : (𝓣).Edag) = (p : (𝓣).Edag) := by
    apply Subtype.ext
    show algebraMap (WC p) (𝓣).B ((p : ℕ) : WC p) = (((p : ℕ) : (𝓣).Edag) : (𝓣).B)
    rw [map_natCast]
    rfl
  show (𝓣).edagToTilde _ = _
  rw [e, map_natCast]
end GroundTheory.PAdicHodge.WAFrac
