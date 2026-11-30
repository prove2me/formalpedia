-- Prove2me | Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
-- name    : GroundTheory_PAdicHodge_ExtRobbaFixedTerm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T18:55:14.660645+00:00
-- url     : https://prove2.me/theorems/410a425a-19c8-51e8-aa53-fe035137dede
-- title:
--   Ext Robba Fixed Term
-- statement:
--   Definitions and structural lemmas for Ext Robba Fixed Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_f1.hex_df.Thm_GroundTheory_PAdicHodge_TeichLift_nontrivial_B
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
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
abbrev πB : T.B := algebraMap Γ T.B T.π
theorem πB_ne_zero : T.πB ≠ 0 := by
  have := T.nontrivial_B
  exact (IsLocalization.Away.algebraMap_isUnit T.π).ne_zero
def DigLe (x : Γ) (Θ : ℝ) : Prop := ∀ n, ‖T.coeff x n‖ ≤ Θ
def IsUnitTerm (P : T.B) (i : ℤ) : Prop :=
  ∃ U ∈ T.int, ‖T.red U‖ = 1 ∧ P = T.πB ^ i * algebraMap Γ T.B U
variable {T}
theorem isUnitTerm_one : T.IsUnitTerm 1 0 :=
  ⟨1, T.int.one_mem, by simp, by simp⟩
theorem isUnitTerm_πB_zpow (i : ℤ) : T.IsUnitTerm (T.πB ^ i) i :=
  ⟨1, T.int.one_mem, by simp, by simp⟩
theorem isUnitTerm_algebraMap {U : Γ} (hU : U ∈ T.int) (h1 : ‖T.red U‖ = 1) :
    T.IsUnitTerm (algebraMap Γ T.B U) 0 :=
  ⟨U, hU, h1, by simp⟩
theorem IsUnitTerm.congr_idx {P : T.B} {i j : ℤ} (h : T.IsUnitTerm P i) (hij : i = j) :
    T.IsUnitTerm P j := hij ▸ h
theorem IsUnitTerm.mul {P P' : T.B} {i i' : ℤ} (h : T.IsUnitTerm P i) (h' : T.IsUnitTerm P' i') :
    T.IsUnitTerm (P * P') (i + i') := by
  obtain ⟨U, hU, hU1, rfl⟩ := h
  obtain ⟨U', hU', hU1', rfl⟩ := h'
  refine ⟨U * U', T.int.mul_mem hU hU', by rw [map_mul, norm_mul, hU1, hU1', one_mul], ?_⟩
  rw [zpow_add₀ T.πB_ne_zero, map_mul]; ring
theorem IsUnitTerm.inv {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) : T.IsUnitTerm P⁻¹ (-i) := by
  obtain ⟨U, hU, hU1, rfl⟩ := h
  obtain ⟨V, hV, hUV⟩ := T.exists_inv_mem_int hU hU1
  have hV1 : ‖T.red V‖ = 1 := by
    have := congrArg (fun y => ‖T.red y‖) hUV
    simpa [map_mul, norm_mul, hU1] using this
  refine ⟨V, hV, hV1, ?_⟩
  have hUVB : algebraMap Γ T.B U * algebraMap Γ T.B V = 1 := by rw [← map_mul, hUV, map_one]
  rw [mul_inv, zpow_neg, inv_eq_of_mul_eq_one_right hUVB]
theorem IsUnitTerm.ne_zero {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) : P ≠ 0 := by
  intro h0
  obtain ⟨U, hU, hU1, hP⟩ := h.inv
  rw [h0, inv_zero] at hP
  have hU0 : algebraMap Γ T.B U = 0 := by
    rcases mul_eq_zero.1 hP.symm with h1 | h1
    · exact absurd h1 (zpow_ne_zero _ T.πB_ne_zero)
    · exact h1
  have : U = 0 := T.algebraMap_injective (by rw [hU0, map_zero])
  rw [this, map_zero, norm_zero] at hU1
  exact zero_ne_one hU1
theorem IsUnitTerm.zpow {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) (k : ℤ) :
    T.IsUnitTerm (P ^ k) (k * i) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact isUnitTerm_one.congr_idx (by ring)
  | succ k ih => rw [zpow_add_one₀ h.ne_zero]; exact (ih.mul h).congr_idx (by ring)
  | pred k ih =>
    rw [zpow_sub_one₀ h.ne_zero]; exact (ih.mul h.inv).congr_idx (by ring)
namespace TeichFrob
variable (F : T.TeichFrob)
def frobPow (k : ℤ) (a : L) : L := ((iterateFrobeniusEquiv L p F.a : RingAut L) ^ k) a
theorem IsUnitTerm.toB {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) : T.IsUnitTerm (F.toB P) i := by
  obtain ⟨U, hU, hU1, rfl⟩ := h
  have hπt : T.IsUnitTerm (F.toB T.πB) 1 := by
    have h1 := (isUnitTerm_πB_zpow (T := T) 1).mul (isUnitTerm_algebraMap F.u_mem_int F.norm_red_u)
    rw [zpow_one, add_zero] at h1
    rw [F.toB_algebraMap, F.φ_π, map_mul]
    exact h1
  have hUt : T.IsUnitTerm (F.toB (algebraMap Γ T.B U)) 0 := by
    rw [F.toB_algebraMap]
    refine isUnitTerm_algebraMap (F.map_int U hU) ?_
    rw [F.red_φ, norm_pow, hU1, one_pow]
  rw [map_mul, map_zpow₀]
  exact ((hπt.zpow i).mul hUt).congr_idx (by ring)
def twist (t : T.B) (ht : t ≠ 0) : AddAut T.B where
  toFun b := t * F.toB b
  invFun b := F.toB.symm (t⁻¹ * b)
  left_inv b := by simp [ht]
  right_inv b := by simp [ht]
  map_add' b c := by simp [mul_add]
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


