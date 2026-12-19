-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.galIso_tildeMap_tTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:30:58.731783+00:00
-- url     : https://prove2.me/submissions/07068ced-ada3-4435-8693-5e3ca04d9c70

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_ae.hex_6d.Thm_GroundTheory_PAdicHodge_WAPeriodT_padicToTilde_eq_ofRad
import Theorems.hex_03.hex_0e.Thm_GroundTheory_PAdicHodge_WAPeriodT_iota_awayToExt_padic
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt
import Theorems.hex_a7.hex_6e.Thm_GroundTheory_PAdicHodge_WAPeriodT_iota_tTildeExt
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective
import Theorems.hex_de.hex_5f.Thm_GroundTheory_PAdicHodge_WAEval_iota_extMap
import Theorems.hex_1a.hex_21.Thm_GroundTheory_PAdicHodge_WAEval_iota_injective
import Theorems.hex_7f.hex_b0.Thm_GroundTheory_PAdicHodge_gal_smul_fontaineT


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
theorem _root_.solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : Gal(PadicAlgCl p/K)) :
    (galIso σ).tildeMap (tTilde p ε) = padicToTilde p ((cycloChar K σ : ℤ_[p]) : ℚ_[p]) * tTilde p ε := by
  set ρ := rhoMid p
  set c := awayToExt p ρ (wittFpbarToAway p (padicToWFrac p ((cycloChar K σ : ℤ_[p]) : ℚ_[p])))
    with hc
  have h : (galIso σ).extMap ρ (tTildeExt p ε ρ) = c * tTildeExt p ε ρ := by
    apply iota_injective inv_p_lt_rhoMid
    rw [iota_extMap, iota_tTildeExt hε hζ, gal_smul_fontaineT, map_mul, hc, iota_awayToExt_padic,
      iota_tTildeExt hε hζ]
  rw [← ofRad_tTildeExt hε hζ ρ, TeichLift.TeichIso.tildeMap_ofRad, h, map_mul, hc,
    ← padicToTilde_eq_ofRad]
end GroundTheory.PAdicHodge.WAPeriodT
