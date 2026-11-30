-- Prove2me | Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
-- name    : BN_M_HalfPlane
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T02:29:33.502125+00:00
-- url     : https://prove2.me/theorems/985dd161-9455-5bc4-b5a2-129e16c59735
-- title:
--   Half Plane
-- statement:
--   Definitions and structural lemmas for Half Plane, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8


set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
namespace BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
def gram (z : n → Fin 2 → ℝ) : Matrix n n ℝ :=
  of fun i j => z i ⬝ᵥ z j
@[simp]
lemma gram_apply (z : n → Fin 2 → ℝ) (i j : n) : gram z i j = z i ⬝ᵥ z j :=
  rfl
def euclid (w : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (w ⬝ᵥ w)
def normalize (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (euclid w)⁻¹ • w
def det2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0
def rotateTo (u x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then u ⬝ᵥ x else det2 u x
def configLeft (z : n → Fin 2 → ℝ) : Finset n :=
  Finset.univ.filter (fun i => z i 0 < 0)
def configRight (z : n → Fin 2 → ℝ) (i0 : n) : Finset n :=
  Finset.univ.filter (fun i => i ≠ i0 ∧ 0 ≤ z i 0)
set_option maxHeartbeats 400000
def permIdx {k p : ℕ} (σ : Equiv.Perm (Fin k)) : ConfigIdx k p ≃ ConfigIdx k p where
  toFun α :=
    match configIdxEquiv k p α with
    | Sum.inl none => idxZ0
    | Sum.inl (some i) => idxZ (σ i)
    | Sum.inr j => idxY j
  invFun α :=
    match configIdxEquiv k p α with
    | Sum.inl none => idxZ0
    | Sum.inl (some i) => idxZ (σ.symm i)
    | Sum.inr j => idxY j
  left_inv α := by
    rw [← (configIdxEquiv k p).symm_apply_apply α]
    rcases configIdxEquiv k p α with o | j
    · rcases o with _ | i
      · simp [idxZ0]
      · simp [idxZ]
    · simp [idxY]
  right_inv α := by
    rw [← (configIdxEquiv k p).symm_apply_apply α]
    rcases configIdxEquiv k p α with o | j
    · rcases o with _ | i
      · simp [idxZ0]
      · simp [idxZ]
    · simp [idxY]
def rotate90 (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then -u 1 else u 0
def perturbTied (z : n → Fin 2 → ℝ) (i0 : n) (v : Fin 2 → ℝ) (ε : ℝ) :
    n → Fin 2 → ℝ :=
  fun i => if i = i0 then z i else z i + ε • v
end
end BN


