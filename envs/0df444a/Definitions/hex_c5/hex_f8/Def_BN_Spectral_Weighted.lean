-- Prove2me | Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
-- name    : BN_Spectral_Weighted
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T12:24:43.767139+00:00
-- url     : https://prove2.me/theorems/c5f8c52b-1802-5266-b31d-4d44b060181c
-- title:
--   Weighted
-- statement:
--   Definitions and structural lemmas for Weighted, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean

import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_2e.hex_65.Thm_BN_exists_nonneg_eigenvector_lambdaMax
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
namespace BN
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
lemma sum_sq_eq_dotProduct (x : n → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by
  simp [dotProduct, pow_two]
lemma isHermitian_dotProduct_mulVec (hB : B.IsHermitian) (x y : n → ℝ) :
    x ⬝ᵥ B *ᵥ y = (B *ᵥ x) ⬝ᵥ y := by
  have hBT : Bᵀ = B := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hB.eq
  rw [dotProduct_mulVec, ← vecMul_transpose, hBT]
variable [Nontrivial n]
noncomputable def lambdaMaxIndex : n :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) ⟨0, Fintype.card_pos⟩
noncomputable def lambdaSecondIndex : n :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) ⟨1, Fintype.one_lt_card⟩
lemma lambdaMaxIndex_ne_lambdaSecondIndex : lambdaMaxIndex (n := n) ≠ lambdaSecondIndex := by
  intro h
  have := congrArg Fin.val
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).injective h)
  exact Nat.zero_ne_one this
lemma eigenvalues_lambdaMaxIndex (hB : B.IsHermitian) :
    hB.eigenvalues lambdaMaxIndex = lambdaMax hB := by
  simp [lambdaMaxIndex, IsHermitian.eigenvalues, lambdaMax, eigs₀]
lemma eigenvalues_lambdaSecondIndex (hB : B.IsHermitian) :
    hB.eigenvalues lambdaSecondIndex = lambdaSecond hB := by
  simp [lambdaSecondIndex, IsHermitian.eigenvalues, lambdaSecond, eigs₀]
lemma eigenvectorBasis_sum_sq (hB : B.IsHermitian) (i : n) :
    ∑ k, (hB.eigenvectorBasis i : n → ℝ) k ^ 2 = 1 := by
  have hn : ‖hB.eigenvectorBasis i‖ = 1 := (hB.eigenvectorBasis).orthonormal.1 i
  rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
lemma eigenvectorBasis_dotProduct (hB : B.IsHermitian) {i j : n} (hij : i ≠ j) :
    (hB.eigenvectorBasis i : n → ℝ) ⬝ᵥ (hB.eigenvectorBasis j : n → ℝ) = 0 := by
  have h0 : ⟪hB.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℝ = 0 :=
    (hB.eigenvectorBasis).orthonormal.inner_eq_zero hij
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
  simpa [dotProduct_comm] using h0
lemma exists_second_eigenvec (hB : B.IsHermitian)
    {u : n → ℝ} (hu : B *ᵥ u = lambdaMax hB • u) (hu1 : ∑ i, u i ^ 2 = 1)
    (_hb : 0 < lambdaSecond hB) :
    ∃ v : n → ℝ, ∑ i, v i ^ 2 = 1 ∧ u ⬝ᵥ v = 0 ∧
      B *ᵥ v = lambdaSecond hB • v := by
  let e0 : n → ℝ := hB.eigenvectorBasis lambdaMaxIndex
  let e1 : n → ℝ := hB.eigenvectorBasis lambdaSecondIndex
  have he0 : B *ᵥ e0 = lambdaMax hB • e0 := by
    simpa [e0, eigenvalues_lambdaMaxIndex] using hB.mulVec_eigenvectorBasis lambdaMaxIndex
  have he1 : B *ᵥ e1 = lambdaSecond hB • e1 := by
    simpa [e1, eigenvalues_lambdaSecondIndex] using
      hB.mulVec_eigenvectorBasis lambdaSecondIndex
  have he0_sq : ∑ k, e0 k ^ 2 = 1 := eigenvectorBasis_sum_sq hB _
  have he1_sq : ∑ k, e1 k ^ 2 = 1 := eigenvectorBasis_sum_sq hB _
  have he01 : e0 ⬝ᵥ e1 = 0 :=
    eigenvectorBasis_dotProduct hB lambdaMaxIndex_ne_lambdaSecondIndex
  have hu1' : u ⬝ᵥ u = 1 := by simpa [sum_sq_eq_dotProduct] using hu1
  have hpair : lambdaMax hB * (e1 ⬝ᵥ u) = lambdaSecond hB * (e1 ⬝ᵥ u) := by
    have hsa := isHermitian_dotProduct_mulVec hB u e1
    rw [hu, he1, dotProduct_smul, smul_dotProduct] at hsa
    simp only [smul_eq_mul] at hsa
    rw [dotProduct_comm u e1] at hsa
    exact hsa.symm
  let w : n → ℝ := e1 - (e1 ⬝ᵥ u) • u
  have hw_ortho : u ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu1']
    rw [dotProduct_comm u e1]
    ring
  have hw_eigen : B *ᵥ w = lambdaSecond hB • w := by
    simp only [w, mulVec_sub, mulVec_smul, he1, hu, smul_smul]
    rw [smul_sub, smul_smul]
    congr 1
    rw [mul_comm, hpair, mul_comm]
  by_cases hw : w = 0
  · set c := e1 ⬝ᵥ u
    have hpar : e1 = c • u := by
      simpa [w, c, sub_eq_zero] using hw
    have hab : lambdaMax hB = lambdaSecond hB := by
      have : lambdaMax hB • e1 = lambdaSecond hB • e1 := by
        calc
          lambdaMax hB • e1 = lambdaMax hB • (c • u) := by rw [hpar]
          _ = c • (lambdaMax hB • u) := by
            rw [smul_smul, mul_comm, ← smul_smul]
          _ = c • (B *ᵥ u) := by rw [hu]
          _ = B *ᵥ (c • u) := by rw [mulVec_smul]
          _ = B *ᵥ e1 := by rw [hpar]
          _ = lambdaSecond hB • e1 := he1
      have he1_ne : e1 ≠ 0 := by
        intro h
        simp [h] at he1_sq
      exact smul_left_injective ℝ he1_ne this
    refine ⟨e0, he0_sq, ?_, ?_⟩
    · have hc0 : c ≠ 0 := by
        intro hc
        have : e1 = 0 := by simpa [hc] using hpar
        have : ∑ k, e1 k ^ 2 = 0 := by simp [this]
        simp [this] at he1_sq
      have : c * (u ⬝ᵥ e0) = 0 := by
        calc
          c * (u ⬝ᵥ e0) = (c • u) ⬝ᵥ e0 := by
            rw [smul_dotProduct, smul_eq_mul]
          _ = e1 ⬝ᵥ e0 := by rw [← hpar]
          _ = 0 := by rw [dotProduct_comm, he01]
      exact (mul_eq_zero.mp this).resolve_left hc0
    · rw [he0, hab]
  · have hwsq_pos : 0 < ∑ i, w i ^ 2 := by
      have hnn : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn ?_
      intro h0
      apply hw
      rw [sum_sq_eq_dotProduct] at h0
      exact dotProduct_self_eq_zero.mp h0.symm
    set s := Real.sqrt (∑ i, w i ^ 2)
    have hspos : 0 < s := Real.sqrt_pos.mpr hwsq_pos
    refine ⟨s⁻¹ • w, ?_, ?_, ?_⟩
    · have hs2 : s ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt (le_of_lt hwsq_pos)
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, ← hs2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hspos.ne')]
    · simp [dotProduct_smul, hw_ortho]
    · simp [mulVec_smul, hw_eigen, smul_comm s⁻¹]
structure SpectralSlice (hB : B.IsHermitian) (hnn : ∀ i j, 0 ≤ B i j) where
  a : ℝ
  b : ℝ
  u : n → ℝ
  v : n → ℝ
  X : Matrix n n ℝ
  ha : a = lambdaMax hB
  hb : b = max (lambdaSecond hB) 0
  hu_nonneg : ∀ i, 0 ≤ u i
  hu_unit : ∑ i, u i ^ 2 = 1
  hu_eigen : B *ᵥ u = a • u
  hv_sq : ∑ i, v i ^ 2 = if 0 < b then 1 else 0
  hv_ortho : u ⬝ᵥ v = 0
  hv_eigen : B *ᵥ v = b • v
  hX : X = a • vecMulVec u u + b • vecMulVec v v
noncomputable def spectralSlice (hB : B.IsHermitian) (hnn : ∀ i j, 0 ≤ B i j) :
    SpectralSlice hB hnn :=
  let hu := exists_nonneg_eigenvector_lambdaMax (n := n) hB hnn
  let u := hu.choose
  let hu0 := hu.choose_spec.1
  let hu1 := hu.choose_spec.2.1
  let hue := hu.choose_spec.2.2
  if hb : 0 < lambdaSecond hB then
    let hv := exists_second_eigenvec hB hue hu1 hb
    let v := hv.choose
    { a := lambdaMax hB
      b := lambdaSecond hB
      u := u
      v := v
      X := lambdaMax hB • vecMulVec u u + lambdaSecond hB • vecMulVec v v
      ha := rfl
      hb := (max_eq_left hb.le).symm
      hu_nonneg := hu0
      hu_unit := hu1
      hu_eigen := hue
      hv_sq := by
        have hv1 := hv.choose_spec.1
        simpa [hb] using hv1
      hv_ortho := hv.choose_spec.2.1
      hv_eigen := hv.choose_spec.2.2
      hX := rfl }
  else
    { a := lambdaMax hB
      b := 0
      u := u
      v := 0
      X := lambdaMax hB • vecMulVec u u
      ha := rfl
      hb := (max_eq_right (not_lt.mp hb)).symm
      hu_nonneg := hu0
      hu_unit := hu1
      hu_eigen := hue
      hv_sq := by simp
      hv_ortho := by simp
      hv_eigen := by simp
      hX := by simp }
namespace SpectralSlice
variable {hB : B.IsHermitian} {hnn : ∀ i j, 0 ≤ B i j}
variable (s : SpectralSlice hB hnn)
noncomputable def embed (i : n) : Fin 2 → ℝ :=
  ![Real.sqrt s.a * s.u i, Real.sqrt s.b * s.v i]
end SpectralSlice
section Support
variable {G : SimpleGraph n} [DecidableRel G.Adj]
end Support
namespace SpectralSlice
variable {hB : B.IsHermitian} {hnn : ∀ i j, 0 ≤ B i j}
variable (s : SpectralSlice hB hnn)
variable {G : SimpleGraph n} [DecidableRel G.Adj]
include s hnn
end SpectralSlice
end BN


