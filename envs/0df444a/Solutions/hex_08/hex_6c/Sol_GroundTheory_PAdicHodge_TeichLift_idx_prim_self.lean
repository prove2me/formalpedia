-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.idx_prim_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:34:33.445039+00:00
-- url     : https://prove2.me/submissions/aa707801-95a4-4055-959b-1c42f5d4dd0b

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Theorems.hex_22.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_prim_le
import Theorems.hex_7b.hex_0d.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_prim
import Theorems.hex_85.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_mem
import Theorems.hex_36.hex_32.Thm_GroundTheory_PAdicHodge_Laurent_le_highIndex
import Theorems.hex_28.hex_32.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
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
open Polynomial
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution :
    lowIndex (T.zcoeff (ξ : Γ)) ‖T.coeff (ξ : Γ) 0‖ = 0 ∧
      highIndex (T.zcoeff (ξ : Γ)) ‖T.coeff (ξ : Γ) 0‖ = 1 := by
  set r := ‖T.coeff (ξ : Γ) 0‖
  have hr0 : 0 < r := norm_pos_iff.2 hξ.coeff_zero_ne
  have hr1 : r < 1 := hξ.norm_coeff_zero_lt
  have hc := T.convergesAt_of_mem_int ξ.2 hr0 hr1
  have hne : T.zcoeff (ξ : Γ) ≠ 0 := by
    intro h; have := congrFun h 0; rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, T.zcoeff_natCast] at this
    exact hξ.coeff_zero_ne this
  have hg : gaussNorm (T.zcoeff (ξ : Γ)) r = r := by rw [T.gaussNorm_prim hξ hr0 hr1, max_self]
  have hmem0 : (0 : ℤ) ∈ domSet (T.zcoeff (ξ : Γ)) r := by
    simp only [domSet, Set.mem_setOf_eq, hg]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, T.zcoeff_natCast]; simp [r]
  have hmem1 : (1 : ℤ) ∈ domSet (T.zcoeff (ξ : Γ)) r := by
    simp only [domSet, Set.mem_setOf_eq, hg]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, T.zcoeff_natCast, hξ.norm_coeff_one, one_mul,
      Nat.cast_one, zpow_one]
  have hnot : ∀ n : ℤ, n ∈ domSet (T.zcoeff (ξ : Γ)) r → 0 ≤ n ∧ n ≤ 1 := by
    intro n hn
    simp only [domSet, Set.mem_setOf_eq, hg] at hn
    rcases lt_or_ge n 0 with h0 | h0
    · rw [T.zcoeff_of_neg _ h0, norm_zero, zero_mul] at hn; exact absurd hn hr0.ne
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨h0, ?_⟩
    by_contra hk
    push_neg at hk
    rw [T.zcoeff_natCast, zpow_natCast] at hn
    have hk2 : 2 ≤ k := by omega
    have : ‖T.coeff (ξ : Γ) k‖ * r ^ k ≤ r ^ 2 :=
      (mul_le_mul_of_nonneg_right (T.norm_coeff_prim_le hξ k) (by positivity)).trans
        (by rw [one_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le hk2)
    nlinarith
  refine ⟨le_antisymm (lowIndex_le hr0 hc hne hmem0) (hnot _ (lowIndex_mem hr0 hc hne)).1,
    le_antisymm (hnot _ (highIndex_mem hr0 hc hne)).2 (le_highIndex hr0 hc hne hmem1)⟩
end GroundTheory.PAdicHodge.TeichLift
