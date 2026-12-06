-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.IsACrisFraction.mem_unramifiedClosure
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:59:58.655113+00:00
-- url     : https://prove2.me/submissions/37fec946-d9d6-4e8f-8fe1-82a1c115c816

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_d6.hex_13.Thm_GroundTheory_PAdicHodge_ACris_exists_approx_of_isACrisFraction
import Theorems.hex_81.hex_66.Thm_GroundTheory_PAdicHodge_ACris_isACrisFraction_of_mem
import Theorems.hex_5f.hex_76.Thm_GroundTheory_PAdicHodge_ACris_norm_p_algCl_lt_one
import Theorems.hex_50.hex_7b.Thm_GroundTheory_PAdicHodge_mem_unramifiedClosure_of_forall_approx
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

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
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
theorem solution {y : PadicAlgCl p} (hy : IsACrisFraction y) :
    y ∈ unramifiedClosure p := by
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hp1 := norm_p_algCl_lt_one (p := p)
  have hnp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (zero_lt_one.trans_le (le_max_left 1 ‖y‖)))
    hp1
  set y' := (p : PadicAlgCl p) ^ n * y
  have hy'1 : ‖y'‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖(p : PadicAlgCl p)‖ ^ n * ‖y‖ ≤ (max 1 ‖y‖)⁻¹ * max 1 ‖y‖ :=
          mul_le_mul hn.le (le_max_right _ _) (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne'
  have hy'f : IsACrisFraction y' := (isACrisFraction_of_mem (pow_mem (natCast_mem _ p) n)).mul hy
  have hy' : y' ∈ unramifiedClosure p := mem_unramifiedClosure_of_forall_approx fun m =>
    exists_approx_of_isACrisFraction m y' hy'f hy'1
  have : y = ((p : PadicAlgCl p) ^ n)⁻¹ * y' := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpne), one_mul]
  rw [this]
  exact mul_mem (inv_mem (pow_mem (natCast_mem _ p) n)) hy'
