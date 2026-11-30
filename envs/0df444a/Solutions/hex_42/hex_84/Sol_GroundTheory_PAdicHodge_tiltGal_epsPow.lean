-- Prove2me | solution 1 for GroundTheory.PAdicHodge.tiltGal_epsPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:05:07.740712+00:00
-- url     : https://prove2.me/submissions/bea53191-7219-4539-aea2-ec356875e76d

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_7a.hex_b5.Thm_GroundTheory_PAdicHodge_coe_untilt_iterate_pow_eq_one
import Theorems.hex_58.hex_3d.Thm_GroundTheory_PAdicHodge_coe_untilt_iterate_tiltGal
import Theorems.hex_f7.hex_40.Thm_GroundTheory_PAdicHodge_gal_smul_eq_pow_of_pow_eq_one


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
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (σ : Gal(PadicAlgCl p/K)) (a : ℤ_[p]) :
    tiltGal σ (epsPow hε a) = epsPow hε ((cycloChar K σ : ℤ_[p]) * a) := by
  refine tilt_ext_untilt fun n => Subtype.ext ?_
  rw [coe_untilt_iterate_tiltGal, untilt_iterate_epsPow, untilt_iterate_epsPow, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_pow, smul_pow', gal_smul_eq_pow_of_pow_eq_one σ (coe_untilt_iterate_pow_eq_one hε n),
    ← pow_mul, map_mul]
  refine pow_eq_pow_of_mod_eq (coe_untilt_iterate_pow_eq_one hε n) ?_
  rw [ZMod.val_mul, Nat.mod_mod]
end GroundTheory.PAdicHodge
