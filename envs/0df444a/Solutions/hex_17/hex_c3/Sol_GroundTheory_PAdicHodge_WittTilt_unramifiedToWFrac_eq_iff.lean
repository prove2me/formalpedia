-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.unramifiedToWFrac_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:03:30.564314+00:00
-- url     : https://prove2.me/submissions/ef7438cd-4f6b-4307-a07b-93268717ac26

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Theorems.hex_b2.hex_f0.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToBCrisPlus_unramifiedToWFrac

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
open _root_.WittVector PhiGamma EigenWitt ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution {u : unramifiedClosure p} {x : WFrac p} :
    unramifiedToWFrac p u = x ↔ wittFpbarToBCrisPlus p x = unramifiedToBCrisPlus u :=
  ⟨fun h => h ▸ wittFpbarToBCrisPlus_unramifiedToWFrac u,
    fun h => wittFpbarToBCrisPlus_injective (by rw [h, wittFpbarToBCrisPlus_unramifiedToWFrac])⟩
end GroundTheory.PAdicHodge.WittTilt
