-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:35:19.983303+00:00
-- url     : https://prove2.me/submissions/ed48235c-583b-4706-8399-8eb2faf948c9

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_cb.hex_c3.Thm_GroundTheory_PAdicHodge_TeichLift_tay_zero
import Theorems.hex_cf.hex_c0.Thm_GroundTheory_PAdicHodge_TeichLift_tay_succ
import Theorems.hex_76.hex_82.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_next_eq
import Theorems.hex_47.hex_e2.Thm_GroundTheory_PAdicHodge_TeichLift_mult_next
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
import Theorems.hex_06.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0) :
    ∃ J : ℕ, (J : ℤ) ≤ T.mult x (T.ptRad ξ) ∧
      (∀ j ≤ J, T.tay hξ hr.le x j ≠ 0 ∧
        T.ptRad ξ ^ j * T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x j) =
          T.extNorm ρ0 (T.ptRadIoc hξ hr.le) x) ∧
      (∀ j < J, ‖T.ptEval hξ hr.le (T.tay hξ hr.le x j)‖ <
        T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x j)) ∧
      ‖T.ptEval hξ hr.le (T.tay hξ hr.le x J)‖ =
        T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x J) := by
  classical
  set N := fun j => T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x j)
  set v := fun j => ‖T.ptEval hξ hr.le (T.tay hξ hr.le x j)‖
  have hle : ∀ j, v j ≤ N j := fun j => T.norm_ptEval_le hξ hr.le _

  have hind : ∀ J, (∀ j < J, v j < N j) → ∀ j ≤ J, T.tay hξ hr.le x j ≠ 0 ∧
      T.mult (T.tay hξ hr.le x j) (T.ptRad ξ) = T.mult x (T.ptRad ξ) - j ∧
      T.ptRad ξ ^ j * N j = N 0 := by
    intro J hJ j hj
    induction j with
    | zero => exact ⟨hx, by simp [tay_zero], by simp [N]⟩
    | succ j ih =>
      obtain ⟨h0, hm, hn⟩ := ih (by omega)
      have hlt := hJ j (by omega)
      obtain ⟨h0', hm'⟩ := T.mult_next (hξ := hξ) hr h0 hlt
      refine ⟨by rw [tay_succ]; exact h0', by rw [tay_succ, hm', hm]; push_cast; ring, ?_⟩
      have := T.extNorm_next_eq (hξ := hξ) (hr := hr.le) _ hlt
      rw [← hn, pow_succ]
      simp only [N, tay_succ]
      rw [mul_assoc, this]
  have hex : ∃ J, ¬ (v J < N J) := by
    by_contra hcon
    push_neg at hcon
    set M := (T.mult x (T.ptRad ξ)).toNat
    obtain ⟨-, hm, -⟩ := hind (M + 1) (fun j _ => hcon j) (M + 1) le_rfl
    have := T.mult_nonneg (T.tay hξ hr.le x (M + 1)) (T.ptRad ξ)
    have hM : (M : ℤ) = T.mult x (T.ptRad ξ) := Int.toNat_of_nonneg (T.mult_nonneg x _)
    rw [hm] at this
    push_cast at this
    omega
  set J := Nat.find hex
  have hJmin : ∀ j < J, v j < N j := fun j hj => by
    have := Nat.find_min hex hj; push_neg at this; exact this
  have hJ := Nat.find_spec hex
  obtain ⟨-, hmJ, -⟩ := hind J hJmin J le_rfl
  refine ⟨J, ?_, fun j hj => ⟨(hind J hJmin j hj).1, (hind J hJmin j hj).2.2⟩, hJmin,
    le_antisymm (hle J) (not_lt.1 hJ)⟩
  have := T.mult_nonneg (T.tay hξ hr.le x J) (T.ptRad ξ)
  rw [hmJ] at this
  omega
end GroundTheory.PAdicHodge.TeichLift
