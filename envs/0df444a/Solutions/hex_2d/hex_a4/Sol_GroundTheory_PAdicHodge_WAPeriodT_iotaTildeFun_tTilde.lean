-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.iotaTildeFun_tTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:30:48.289508+00:00
-- url     : https://prove2.me/submissions/a700bf7c-b1aa-4f1e-be4e-b1cb0a4983a5

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt
import Theorems.hex_a7.hex_6e.Thm_GroundTheory_PAdicHodge_WAPeriodT_iota_tTildeExt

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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution : iotaTildeFun p (tTilde p ε) = fontaineT ε hε := by
  rw [← ofRad_tTildeExt hε hζ (rhoMid p), iotaTildeFun_ofRad inv_p_lt_rhoMid, iota_tTildeExt hε hζ]
end GroundTheory.PAdicHodge.WAPeriodT
