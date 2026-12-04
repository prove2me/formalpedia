-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.tildeFrobSymm_mem_allRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:16.760678+00:00
-- url     : https://prove2.me/submissions/4c6f9a9c-8b5b-41d3-a8f4-afc9fe9a17c7

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_e8.hex_3d.Thm_GroundTheory_PAdicHodge_WABridge_mem_range_ofRad_of_le
import Theorems.hex_88.hex_b5.Thm_GroundTheory_PAdicHodge_WABridge_tildeFrobSymm_mem_range
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_48.hex_f8.Thm_GroundTheory_PAdicHodge_WAEval_le_rootRadius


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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) :
    (frob ℂ_[p] p).tildeFrobSymm x ∈ allRad p :=
  mem_allRad.2 fun ρ => mem_range_ofRad_of_le (le_rootRadius ρ)
    (tildeFrobSymm_mem_range (mem_allRad.1 hx ρ))
end GroundTheory.PAdicHodge.WABridge
