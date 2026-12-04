-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.gn_padicInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:02:47.278191+00:00
-- url     : https://prove2.me/submissions/20dd33ac-d4d8-4e2e-9acb-75c617114e4a

import Mathlib
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Definitions.hex_62.hex_0f.Def_GroundTheory_PAdicHodge_BCrisNewtonDom
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue
import Theorems.hex_b6.hex_9a.Thm_GroundTheory_PAdicHodge_ACris_inv_p_pos
import Theorems.hex_9f.hex_38.Thm_GroundTheory_PAdicHodge_ACris_rpow_sig
import Theorems.hex_80.hex_e3.Thm_GroundTheory_PAdicHodge_ACris_sig_pos
import Theorems.hex_80.hex_e4.Thm_GroundTheory_PAdicHodge_ACris_pow_rpow_comm
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_10.hex_3c.Thm_GroundTheory_PAdicHodge_WittTilt_gn_natCast_p
import Theorems.hex_f6.hex_85.Thm_GroundTheory_PAdicHodge_WittTilt_gn_pow
import Theorems.hex_5b.hex_32.Thm_GroundTheory_PAdicHodge_WittTilt_gn_unit
import Theorems.hex_45.hex_50.Thm_GroundTheory_PAdicHodge_WittTilt_gn_zero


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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (c : ℤ_[p]) :
    gn ℂ_[p] p ρ (algebraMap (AInf ℂ_[p] p) 𝔸 (IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p c)) =
      ‖c‖ ^ sig p ρ := by
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, map_zero, gn_zero, norm_zero, Real.zero_rpow (sig_pos hρ0 hρ1).ne']
  · have hn : ‖c‖ = ((p : ℝ)⁻¹) ^ c.valuation := by
      conv_lhs => rw [PadicInt.unitCoeff_spec hc]
      rw [norm_mul, PadicInt.norm_units, one_mul, norm_pow, PadicInt.norm_p]
    conv_lhs => rw [PadicInt.unitCoeff_spec hc]
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, gn_mul hρ0 hρ1,
      gn_unit hρ0 hρ1 ((PadicInt.unitCoeff hc).isUnit.map _), one_mul, gn_pow hρ0 hρ1,
      gn_natCast_p hρ0, hn, pow_rpow_comm inv_p_pos.le, rpow_sig hρ0]
end GroundTheory.PAdicHodge.ACris
