-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_theta_logTeich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:48:17.626635+00:00
-- url     : https://prove2.me/submissions/70c9e00f-0ead-492a-8958-641bc131a5a6

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Theorems.hex_62.hex_b2.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_logTeich_eq
import Theorems.hex_2a.hex_96.Thm_GroundTheory_PAdicHodge_ACris_theta_gal_smul
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_ACris_theta_periodT
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x : 𝒪♭} (hx0 : x ≠ 0)
    (hfix : ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = ((PreTilt.untilt x : 𝒪) : ℂ_[p]))
    (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) (σ : Gal(PadicAlgCl p/K)) :
    σ • ((ACris.theta ℂ_[p] p (ACris.logTeich hx) : 𝒪) : ℂ_[p]) =
      ((ACris.theta ℂ_[p] p (ACris.logTeich hx) : 𝒪) : ℂ_[p]) := by
  rw [← ACris.theta_gal_smul, ACris.gal_smul_logTeich_eq untilt_epsilon
    untilt_frobeniusEquiv_symm_epsilon_ne_one hx0 hfix hx σ, map_add, map_mul, ACris.theta_periodT,
    mul_zero, add_zero]
end GroundTheory.PAdicHodge
