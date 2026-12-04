-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.gal_smul_logTeich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:52:12.94848+00:00
-- url     : https://prove2.me/submissions/f62fe858-6de2-4667-95aa-d1796bb73bce

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_71.hex_88.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_logJ
import Theorems.hex_88.hex_13.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_mu
import Theorems.hex_fc.hex_fc.Thm_GroundTheory_PAdicHodge_ACris_logJ_congr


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) {x : 𝒪♭}
    (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) :
    σ • logTeich hx = logTeich (untilt_tiltGal_sub_one_mem σ hx) := by
  have h := mu_mem_pdIdeal (K := ℂ_[p]) (untilt_tiltGal_sub_one_mem σ hx)
  rw [logTeich, logTeich, gal_smul_logJ σ (mu_mem_pdIdeal hx) (by rw [gal_smul_mu]; exact h)]
  exact logJ_congr (gal_smul_mu σ x) _ _
end GroundTheory.PAdicHodge.ACris
