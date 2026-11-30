-- Prove2me | Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
-- name    : CompositionAlgebras_Composition_HermMat
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:27:22.681671+00:00
-- url     : https://prove2.me/theorems/339b1301-a3f6-4e58-ab6e-ff731316da5c
-- title:
--   Herm Mat
-- statement:
--   Definitions and structural lemmas for Herm Mat, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Theorems.hex_be.hex_ac.Thm_CompositionAlgebra_CD_ip_eq
import Theorems.hex_9a.hex_88.Thm_CompositionAlgebra_CD_nf_eq
import Theorems.hex_72.hex_d9.Thm_CompositionAlgebra_IsCompIso_symm
import Theorems.hex_be.hex_5c.Thm_CompositionAlgebra_cdQuaternionEquiv_coords
import Theorems.hex_9c.hex_14.Thm_CompositionAlgebra_cstar_add
import Theorems.hex_ad.hex_09.Thm_CompositionAlgebra_cstar_apply
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_f7.hex_13.Thm_CompositionAlgebra_cstar_mul
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_32.hex_a3.Thm_CompositionAlgebra_cstar_smul
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_0a.hex_fd.Thm_CompositionAlgebra_nf_add
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_92.hex_d4.Thm_CompositionAlgebra_realCompEmb_apply
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_3f.hex_3c.Thm_Octonion_conj_add
import Theorems.hex_de.hex_3e.Thm_Octonion_conj_smul
import Theorems.hex_dc.hex_b6.Thm_Octonion_conj_zero
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_7c.hex_15.Thm_Octonion_octIp_add_left
import Theorems.hex_a1.hex_e0.Thm_Octonion_octIp_add_right
import Theorems.hex_bd.hex_42.Thm_Octonion_octIp_smul_left
import Theorems.hex_03.hex_13.Thm_Octonion_octIp_smul_right
import Theorems.hex_b6.hex_80.Thm_Octonion_octIp_zero_left
import Theorems.hex_8e.hex_ce.Thm_Octonion_octIp_zero_right
import Theorems.hex_03.hex_38.Thm_Octonion_re_conj
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_b2.hex_79.Thm_Octonion_smul_mul
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_89.hex_29.Thm_P2M_Octonion_mul_zero__99c2eb58d618
import Theorems.hex_b1.hex_54.Thm_P2M_Octonion_zero_mul__d2b91823ac9e
attribute [local ext] Octonion.ext
attribute [local simp] CompositionAlgebra.CD.ip_eq
attribute [local simp] CompositionAlgebra.CD.nf_eq
attribute [local simp] CompositionAlgebra.cdQuaternionEquiv_coords
attribute [local simp] CompositionAlgebra.cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.nf_neg
attribute [local simp] CompositionAlgebra.realCompEmb_apply
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.conj_add
attribute [local simp] Octonion.conj_smul
attribute [local simp] Octonion.conj_zero
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.octIp_add_left
attribute [local simp] Octonion.octIp_add_right
attribute [local simp] Octonion.octIp_smul_left
attribute [local simp] Octonion.octIp_smul_right
attribute [local simp] Octonion.octIp_zero_left
attribute [local simp] Octonion.octIp_zero_right
attribute [local simp] Octonion.re_conj
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords
attribute [local simp] P2M_Octonion_mul_zero__99c2eb58d618
attribute [local simp] P2M_Octonion_zero_mul__d2b91823ac9e


set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
namespace CompositionAlgebra
section Conj
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
def cstarLm : C →ₗ[ℝ] C where
  toFun := cstar
  map_add' := cstar_add
  map_smul' := cstar_smul
@[simp] theorem cstarLm_apply (x : C) : cstarLm x = cstar x := rfl
theorem cstar_sum {ι : Type w} (s : Finset ι) (f : ι → C) :
    cstar (∑ k ∈ s, f k) = ∑ k ∈ s, cstar (f k) :=
  map_sum cstarLm f s
end Conj
section Carrier
variable {ι : Type v} {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
def IsHerm (A : Matrix ι ι C) : Prop := ∀ i j, A j i = cstar (A i j)
def HermMat (ι : Type v) (C : Type u) [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [CompositionAlgebra C] : Submodule ℝ (Matrix ι ι C) where
  carrier := {A | IsHerm A}
  add_mem' := by
    intro A B hA hB i j
    simp only [Matrix.add_apply, cstar_add]
    rw [hA i j, hB i j]
  zero_mem' := by intro i j; simp
  smul_mem' := by
    intro r A hA i j
    simp only [Matrix.smul_apply, cstar_smul]
    rw [hA i j]
@[simp] theorem mem_hermMat {A : Matrix ι ι C} : A ∈ HermMat ι C ↔ ∀ i j, A j i = cstar (A i j) :=
  Iff.rfl
instance instFiniteDimensionalHermMat [Fintype ι] [FiniteDimensional ℝ C] :
    FiniteDimensional ℝ (HermMat ι C) :=
  inferInstance
end Carrier
section Mul
variable {ι : Type v} [Fintype ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
theorem symmMul_mem {A B : Matrix ι ι C} (hA : A ∈ HermMat ι C) (hB : B ∈ HermMat ι C) :
    (2 : ℝ)⁻¹ • (A * B + B * A) ∈ HermMat ι C := by
  intro i j
  have hA' : ∀ p q, A q p = cstar (A p q) := hA
  have hB' : ∀ p q, B q p = cstar (B p q) := hB
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, cstar_smul, cstar_add,
    cstar_sum, cstar_mul, ← hA', ← hB']
  rw [add_comm]
def jmul (A B : HermMat ι C) : HermMat ι C :=
  ⟨(2 : ℝ)⁻¹ • ((A : Matrix ι ι C) * B + (B : Matrix ι ι C) * A), symmMul_mem A.2 B.2⟩
@[simp] theorem jmul_coe (A B : HermMat ι C) :
    ((jmul A B : HermMat ι C) : Matrix ι ι C)
      = (2 : ℝ)⁻¹ • ((A : Matrix ι ι C) * B + (B : Matrix ι ι C) * A) := rfl
theorem jmul_comm (A B : HermMat ι C) : jmul A B = jmul B A := by
  apply Subtype.ext
  simp only [jmul_coe]
  rw [add_comm]
theorem jmul_add_left (A A' B : HermMat ι C) :
    jmul (A + A') B = jmul A B + jmul A' B := by
  apply Subtype.ext
  simp only [jmul_coe, Submodule.coe_add, add_mul, mul_add, smul_add]
  abel
theorem jmul_smul_left (r : ℝ) (A B : HermMat ι C) :
    jmul (r • A) B = r • jmul A B := by
  apply Subtype.ext
  simp only [jmul_coe, SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  rw [mul_comm]
theorem jmul_add_right (A B B' : HermMat ι C) :
    jmul A (B + B') = jmul A B + jmul A B' := by
  rw [jmul_comm, jmul_add_left, jmul_comm A B, jmul_comm A B']
theorem jmul_smul_right (r : ℝ) (A B : HermMat ι C) :
    jmul A (r • B) = r • jmul A B := by
  rw [jmul_comm, jmul_smul_left, jmul_comm]
def hermBilin : HermMat ι C →ₗ[ℝ] HermMat ι C →ₗ[ℝ] HermMat ι C :=
  LinearMap.mk₂ ℝ jmul jmul_add_left jmul_smul_left jmul_add_right jmul_smul_right
@[simp] theorem hermBilin_apply (A B : HermMat ι C) : hermBilin A B = jmul A B := rfl
end Mul
section Frame
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
theorem one_mem_hermMat : (1 : Matrix ι ι C) ∈ HermMat ι C := by
  intro i j
  simp only [Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), cstar_zero]
def hermOne : HermMat ι C := ⟨1, one_mem_hermMat⟩
@[simp] theorem hermOne_coe : ((hermOne : HermMat ι C) : Matrix ι ι C) = 1 := rfl
def hermIdem (i : ι) : HermMat ι C :=
  ⟨Matrix.diagonal (fun k => if k = i then (1 : C) else 0), by
    intro a b
    simp only [Matrix.diagonal_apply]
    by_cases h : b = a
    · subst h
      split_ifs <;> simp
    · rw [if_neg h, if_neg (Ne.symm h), cstar_zero]⟩
@[simp] theorem hermIdem_coe (i : ι) :
    ((hermIdem i : HermMat ι C) : Matrix ι ι C)
      = Matrix.diagonal (fun k => if k = i then (1 : C) else 0) := rfl
def hermOff {i j : ι} (hij : i ≠ j) (x : C) : HermMat ι C :=
  ⟨Matrix.single i j x + Matrix.single j i (cstar x), by
    intro a b
    simp only [Matrix.add_apply, Matrix.single_apply, cstar_add, cstar_cstar, cstar_zero,
      add_zero, zero_add]
    split_ifs <;> simp_all⟩
@[simp] theorem hermOff_coe {i j : ι} (hij : i ≠ j) (x : C) :
    ((hermOff hij x : HermMat ι C) : Matrix ι ι C)
      = Matrix.single i j x + Matrix.single j i (cstar x) := rfl
@[simp] theorem hermOff_apply {i j : ι} (hij : i ≠ j) (x : C) :
    ((hermOff hij x : HermMat ι C) : Matrix ι ι C) i j = x := by
  simp [hermOff_coe, Matrix.single_apply, hij, Ne.symm hij]
end Frame
section Assoc
variable {ι : Type v} [Fintype ι] {C : Type u} [Ring C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
end Assoc
section Transport
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type w} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
theorem IsCompIso.map_ip {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f) (x y : C) :
    ip (f x) (f y) = ip x y := by
  have h := hf.map_nf (x + y)
  rw [map_add, nf_add, nf_add, hf.map_nf x, hf.map_nf y] at h
  linarith
theorem IsCompIso.map_cstar {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f) (x : C) :
    f (cstar x) = cstar (f x) := by
  rw [cstar_apply, cstar_apply, map_sub, map_smul, hf.map_one]
  congr 2
  rw [← hf.map_one, hf.map_ip]
variable {ι : Type v} [Fintype ι]
def hermCongr {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f) : HermMat ι C ≃ₗ[ℝ] HermMat ι D where
  toFun A := ⟨(A : Matrix ι ι C).map f, by
    intro i j
    simp only [Matrix.map_apply]
    rw [A.2 i j, hf.map_cstar]⟩
  map_add' A B := by apply Subtype.ext; ext i j; simp [Matrix.map_apply]
  map_smul' r A := by apply Subtype.ext; ext i j; simp [Matrix.map_apply]
  invFun A := ⟨(A : Matrix ι ι D).map f.symm, by
    intro i j
    simp only [Matrix.map_apply]
    rw [A.2 i j, ← hf.symm.map_cstar]⟩
  left_inv A := by apply Subtype.ext; ext i j; simp [Matrix.map_apply]
  right_inv A := by apply Subtype.ext; ext i j; simp [Matrix.map_apply]
end Transport
section Examples
open scoped Quaternion
end Examples
end CompositionAlgebra


