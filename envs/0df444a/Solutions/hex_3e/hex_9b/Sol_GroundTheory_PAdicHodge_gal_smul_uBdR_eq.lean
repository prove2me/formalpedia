-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_uBdR_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:37:58.199327+00:00
-- url     : https://prove2.me/submissions/073895df-4722-43dc-9350-3d91422a6dbc

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_ec.hex_85.Thm_GroundTheory_PAdicHodge_kummerEta_eq_epsPow
import Theorems.hex_1e.hex_83.Thm_GroundTheory_PAdicHodge_fontaineT_congr
import Theorems.hex_3a.hex_27.Thm_GroundTheory_PAdicHodge_fontaineT_epsPow
import Theorems.hex_74.hex_48.Thm_GroundTheory_PAdicHodge_gal_smul_uBdR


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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt (φi ε) ≠ 1)
    (σ : Gal(PadicAlgCl p/K)) :
    σ • uBdR p = uBdR p + algebraMap ℚ_[p] 𝔹 (kummerC hε hζ σ : ℚ_[p]) * fontaineT ε hε := by
  rw [gal_smul_uBdR, fontaineT_congr (kummerEta_eq_epsPow hε hζ σ) _ (untilt_epsPow hε _),
    fontaineT_epsPow]
end GroundTheory.PAdicHodge
