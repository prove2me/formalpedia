-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.ofRad_tTildeExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:21:34.665249+00:00
-- url     : https://prove2.me/submissions/7cbf5d1a-3d6b-4bd8-8e8c-6b9f64d2bbd6

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_56.hex_60.Thm_GroundTheory_PAdicHodge_WAPeriodT_res_tTildeExt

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
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) : (𝓣).ofRad ρ (tTildeExt p ε ρ) = tTilde p ε := by
  let ρ3 : Set.Ioo (0 : ℝ) 1 := ⟨min ρ (rhoMid p), lt_min ρ.2.1 (rhoMid p).2.1,
    min_lt_of_left_lt ρ.2.2⟩
  rw [tTilde, ← (𝓣).ofRad_res (ρ1 := ρ3) (min_le_left _ _), ← (𝓣).ofRad_res (ρ1 := ρ3) (min_le_right _ _),
    res_tTildeExt hε hζ, res_tTildeExt hε hζ]
end GroundTheory.PAdicHodge.WAPeriodT
