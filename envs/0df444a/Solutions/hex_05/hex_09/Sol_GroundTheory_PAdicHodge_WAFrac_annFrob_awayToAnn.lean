-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annFrob_awayToAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:11:42.812709+00:00
-- url     : https://prove2.me/submissions/adc2bf65-6031-4660-be42-ae4b4fcbe1bf

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_d9.hex_7c.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_annFrob_coeAnn
import Theorems.hex_fe.hex_77.Thm_GroundTheory_PAdicHodge_WAPeriodT_toB_phiAway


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
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1}
  (h : (ρ1 : ℝ) ≤ (frob ℂ_[p] p).powRadius ρ0) (hs : (((frob ℂ_[p] p).powRad σ0 :
    Set.Ioc (0 : ℝ) ((frob ℂ_[p] p).powRadius ρ0)) : ℝ) ≤ σ1)
  (hσ : (p : ℝ)⁻¹ ≤ σ0) (hσ1 : (p : ℝ)⁻¹ ≤ σ1)
omit h hs hσ hσ1
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (z : 𝔸) :
    (frob ℂ_[p] p).annFrob (awayToAnn ρ0 σ0 z) =
      awayToAnn ((frob ℂ_[p] p).powRadius ρ0) ((frob ℂ_[p] p).powRad σ0) (phiAway ℂ_[p] p z) := by
  rw [awayToAnn, RingHom.comp_apply, TeichLift.TeichFrob.annFrob_coeAnn, awayToAnn, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (WAPeriodT.toB_phiAway z).symm
end GroundTheory.PAdicHodge.WAFrac
