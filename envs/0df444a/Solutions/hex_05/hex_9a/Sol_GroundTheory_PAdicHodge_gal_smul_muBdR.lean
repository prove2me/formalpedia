-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_muBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:54.935182+00:00
-- url     : https://prove2.me/submissions/a622328b-0349-4d2e-bc03-9b44e7dddfef

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Theorems.hex_4b.hex_94.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_teichmuller
import Theorems.hex_e4.hex_96.Thm_GroundTheory_PAdicHodge_gal_smul_wittToBDeRhamPlus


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
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : Gal(PadicAlgCl p/L))
    (ε : 𝒪♭) :
    σ • muBdR p ε = wittToBDeRhamPlus 𝒪 p (teichmuller p
      (preTiltMap p (galCp σ : ℂ_[p] →+* ℂ_[p]) (AInf.norm_galCp_toRingHom σ) ε)) - 1 := by
  rw [muBdR, gal_smul_wittToBDeRhamPlus, AInf.mu, smul_sub, smul_one, AInf.gal_smul_teichmuller,
    map_sub, map_one]
end GroundTheory.PAdicHodge
