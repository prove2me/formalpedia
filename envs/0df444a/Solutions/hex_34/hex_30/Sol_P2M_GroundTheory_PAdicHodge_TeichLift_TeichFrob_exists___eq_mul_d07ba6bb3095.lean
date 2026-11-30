-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_d07ba6bb3095
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:21.018847+00:00
-- url     : https://prove2.me/submissions/6e76416d-06d3-4239-863c-34e72041e9c7

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_17.hex_bb.Thm_GroundTheory_PAdicHodge_exists_root_of_isAlgClosed
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_ab.hex_c9.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11
import Theorems.hex_ec.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approx_eq_finSum
import Theorems.hex_bd.hex_b0.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approx_mem
import Theorems.hex_0d.hex_f8.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approxCoeff_weight_le
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_37.hex_5f.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_of_mem_span
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_08.hex_87.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_coeff_eq
import Theorems.hex_ba.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_mk_sub_finSum_mem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
variable {F}
variable (F)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) {w : Γ} (hw0 : T.red w ≠ 0) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw : ConvergesAt (T.zcoeff w) ρ) {Y : ℝ} (hY : 0 ≤ Y)
    (hW : gaussNorm (T.zcoeff w) ρ ≤ Y ^ (p ^ F.a - 1)) :
    ∃ y : Γ, T.red y ≠ 0 ∧ F.φ y = w * y ∧ ∀ n : ℕ, ‖T.coeff y n‖ * ρ ^ n ≤ Y := by
  have hq := F.two_le_q ha
  have hu0 : ∀ n : ℕ, T.red F.u ^ n ≠ 0 := fun n =>
    pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [F.norm_red_u]; exact one_ne_zero))
  choose r hr hr0 using fun (n : ℕ) (e : L) => exists_root_of_isAlgClosed hq (hu0 n) (T.red w) e
  refine ⟨T.ofCoeff (F.approxCoeff w r), ?_, ?_, fun n => ?_⟩
  · rw [← T.coeff_zero, T.coeff_ofCoeff]
    exact hr0 0 _ (by simp [approx]) hw0
  · set y := T.ofCoeff (F.approxCoeff w r)
    have hall : ∀ n, F.φ y - w * y ∈ Ideal.span {T.π ^ n} := fun n => by
      have h1 : y - F.approx w r n ∈ Ideal.span {T.π ^ n} := by
        rw [F.approx_eq_finSum]; exact T.mk_sub_finSum_mem _ n
      have : F.φ y - w * y = (F.φ (F.approx w r n) - w * F.approx w r n) +
          (F.φ (y - F.approx w r n) - w * (y - F.approx w r n)) := by
        rw [map_sub]; ring
      rw [this]
      exact add_mem (approx_mem hr n) (sub_mem (F.φ_mem_span_pow h1) (Ideal.mul_mem_left _ _ h1))
    have h0 : F.φ y - w * y = 0 := T.eq_of_coeff_eq (funext fun n => by
      rw [T.coeff_zero_elem]; exact T.coeff_of_mem_span (hall (n + 1)) n le_rfl)
    exact sub_eq_zero.1 h0
  · rw [T.coeff_ofCoeff]
    exact approxCoeff_weight_le ha hr hρ0 hρ1 hw hY hW n
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
