-- Prove2me | Definitions.hex_4c.hex_d4.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
-- name    : QuantumInfo_ForMathlib_HermitianMat_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:55.70171+00:00
-- url     : https://prove2.me/theorems/4cd47e7d-9c3b-54d5-8a1b-7a54076bb441
-- title:
--   Hermitian matrices
-- statement:
--   The Hermitian matrix type and its matrix projection, algebraic operations, and real scalar structure.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ForMathlib/HermitianMat/Basic.lean#L1-L802

import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.hex_84.hex_02.Def_QuantumInfo_ForMathlib_Matrix
import Definitions.hex_94.hex_56.Def_QuantumInfo_ForMathlib_Misc
import Definitions.hex_57.hex_4f.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Order.CompletePartialOrder

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

@[expose] public section

/-- The type of Hermitian matrices, as a `Subtype`. Equivalent to a `Matrix n n α` bundled
with the fact that `Matrix.IsHermitian`. -/
def HermitianMat (n : Type*) (α : Type*) [AddGroup α] [StarAddMonoid α] :=
  (selfAdjoint (Matrix n n α) : Type (max u_1 u_2))

namespace HermitianMat

variable {α R 𝕜 : Type*} {m n : Type*}

variable [Star R] [TrivialStar R]

variable [RCLike 𝕜]

section addgroup

variable [AddGroup α] [StarAddMonoid α]

instance [IsEmpty n] : Subsingleton (HermitianMat n α) where
  allEq _ _ := Subtype.ext <| Subsingleton.elim _ _

@[coe] def mat : HermitianMat n α → Matrix n n α :=
  Subtype.val

instance : Coe (HermitianMat n α) (Matrix n n α) := ⟨mat⟩

@[simp]
lemma val_eq_coe (A : HermitianMat n α) : A.val = A := by
  rfl

@[simp]
lemma mat_mk (x : Matrix n n α) (h) : mat ⟨x, h⟩ = x := by
  rfl

/-- Alias for HermitianMat.property or HermitianMat.2, this gets the fact that the value
  is actually `IsHermitian`.-/
theorem H (A : HermitianMat n α) : A.mat.IsHermitian :=
  A.2

@[ext] protected lemma ext {A B : HermitianMat n α} : A.mat = B.mat → A = B :=
  Subtype.ext

instance instFun : FunLike (HermitianMat n α) n (n → α) where
  coe M := (M : Matrix n n α)
  coe_injective _ _ h := HermitianMat.ext h

@[simp]
lemma mat_apply {A : HermitianMat n α} {i j : n} : A.mat i j = A i j := by
  rfl

instance : AddGroup (HermitianMat n α) :=
  AddSubgroup.toAddGroup _

instance [IsEmpty n] : Unique (HermitianMat n α) where
  default := 0
  uniq a := by ext; exact (IsEmpty.false ‹_›).elim

@[simp, norm_cast]
lemma mat_zero : (0 : HermitianMat n α).mat = 0 := by
  rfl

@[simp]
lemma mk_zero (h : (0 : Matrix n n α).IsHermitian) : ⟨0, h⟩ = (0 : HermitianMat n α) := by
  rfl

@[simp]
lemma zero_apply (i j : n) : (0 : HermitianMat n 𝕜) i j = 0 := by
  rfl

@[simp, norm_cast]
lemma mat_add (A B : HermitianMat n α) :
    (A + B).mat = A.mat + B.mat := by
  rfl

@[simp, norm_cast]
lemma mat_sub (A B : HermitianMat n α) :
    (A - B).mat = A.mat - B.mat := by
  rfl

@[simp, norm_cast]
lemma mat_neg (A : HermitianMat n α) :
    (-A).mat = -A.mat := by
  rfl

section smul

variable [SMul R α] [StarModule R α]

instance : SMul R (HermitianMat n α) :=
  ⟨fun c A ↦ ⟨c • A.mat, (IsSelfAdjoint.all _).smul A.H⟩⟩

@[simp, norm_cast]
lemma mat_smul (c : R) (A : HermitianMat n α) :
    (c • A).mat = c • A.mat := by
  rfl

end smul

section topology

variable [TopologicalSpace α]

instance : TopologicalSpace (HermitianMat n α) :=
  inferInstanceAs (TopologicalSpace (selfAdjoint _))

instance [T2Space α] : T2Space (HermitianMat m α) :=
  inferInstanceAs <| T2Space (selfAdjoint _)

@[fun_prop]
lemma continuous_mat : Continuous (HermitianMat.mat : HermitianMat n α → Matrix n n α) := by
  fun_prop

variable [IsTopologicalAddGroup α]

instance : ContinuousAdd (HermitianMat n α) :=
  inferInstanceAs (ContinuousAdd (selfAdjoint _))

instance : ContinuousNeg (HermitianMat n α) :=
  inferInstanceAs (ContinuousNeg (selfAdjoint _))

instance : IsTopologicalAddGroup (HermitianMat n α) where

variable  [TopologicalSpace R] [SMul R α] [ContinuousSMul R α] [StarModule R α]

set_option backward.isDefEq.respectTransparency false in
instance : ContinuousSMul R (HermitianMat n α) where
  continuous_smul := by
    apply continuous_induced_rng.mpr
    change Continuous fun p : R × HermitianMat n α => p.1 • p.2.mat
    exact continuous_fst.smul (continuous_mat.comp continuous_snd)

instance : IsTopologicalAddGroup (HermitianMat n 𝕜) := inferInstance

instance : ContinuousSMul ℝ (HermitianMat n ℂ) := inferInstance

instance : T3Space (HermitianMat n 𝕜) :=
  inferInstanceAs (T3Space (selfAdjoint _))

end topology

section mulAction

variable [Monoid R] [MulAction R α] [StarModule R α]

instance : MulAction R (HermitianMat n α) :=
  Function.Injective.mulAction Subtype.val Subtype.coe_injective mat_smul

end mulAction

end addgroup

section addcommgroup

variable [AddCommGroup α] [StarAddMonoid α]

instance : AddCommGroup (HermitianMat n α) :=
  AddSubgroup.toAddCommGroup _

section module

variable [Semiring R] [Module R α] [StarModule R α]

instance : Module R (HermitianMat n α) :=
  inferInstanceAs (Module R (selfAdjoint (Matrix n n α)))

end module

end addcommgroup

section ring

variable [NonAssocRing α] [StarRing α] [DecidableEq n]

instance : One (HermitianMat n α) :=
  ⟨1, by
    simp [selfAdjoint.mem_iff, ← Matrix.ext_iff,
      Matrix.one_apply, apply_ite (β := α), eq_comm]⟩

@[simp, norm_cast]
lemma mat_one : (1 : HermitianMat n α).mat = 1 := by
  rfl

@[simp]
lemma one_apply (i j : n) : (1 : HermitianMat n α) i j = (1 : Matrix n n α) i j := by
  rfl

noncomputable instance : AddCommMonoidWithOne (HermitianMat n 𝕜) where

instance [i : Nonempty n] : NeZero (1 : HermitianMat n 𝕜) := by
  constructor
  intro h
  simpa using congr($h i.some i.some)

end ring

section commring

variable [CommRing α] [StarRing α] [DecidableEq m] [Fintype m]

variable (A : HermitianMat m α) (n : ℕ) (z : ℤ)

noncomputable instance instInv : Inv (HermitianMat m α) :=
  ⟨fun x ↦ ⟨x⁻¹, x.H.inv⟩⟩

@[simp, norm_cast]
lemma mat_inv : (A⁻¹).mat = A.mat⁻¹ := by
  rfl

noncomputable instance instPow : Pow (HermitianMat m α) ℕ :=
  ⟨fun x n ↦ ⟨x ^ n, x.H.pow n⟩⟩

@[simp, norm_cast]
lemma mat_pow (n : ℕ) : (A ^ n).mat = A.mat ^ n := by
  rfl

noncomputable instance instZPow : Pow (HermitianMat m α) ℤ :=
  ⟨fun x z ↦ ⟨x ^ z, x.H.zpow z⟩⟩

@[simp]
lemma mat_zpow (z : ℤ) : (A ^ z).mat = A.mat ^ z := by
  rfl

add_aesop_rules safe norm (rule_sets := [Commutes])
  [mat_zero, mat_one, mat_smul, mat_add, mat_sub, mat_neg, mat_pow, mat_zpow, mat_inv]

end commring

section rclike

variable [Finite n] in
instance FiniteDimensional : FiniteDimensional ℝ (HermitianMat n 𝕜) :=
  FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ (Matrix n n 𝕜))

@[simp]
lemma im_diag_eq_zero (A : HermitianMat n 𝕜) (x : n) :
    RCLike.im (A x x) = 0 := by
  simpa [CharZero.eq_neg_self_iff] using congrArg (RCLike.im <| · x x) A.H.symm

@[simp]
lemma complex_im_eq_zero (A : HermitianMat n ℂ) (x : n) :
    (A x x).im = 0 :=
  A.im_diag_eq_zero x

end rclike

section conj

variable [CommRing α] [StarRing α] [Fintype n]

variable (A : HermitianMat n α)

set_option backward.isDefEq.respectTransparency false in
/-- The Hermitian matrix given by conjugating by a (possibly rectangular) Matrix. If we required `B` to be
square, this would apply to any `Semigroup`+`StarMul` (as proved by `IsSelfAdjoint.conjugate`). But this lets
us conjugate to other sizes too, as is done in e.g. Kraus operators. That is, it's a _heterogeneous_ conjguation.
-/
def conj {m} (B : Matrix m n α) : HermitianMat n α →+ HermitianMat m α where
  toFun A :=
    ⟨B * A.mat * B.conjTranspose, by
    ext
    simp only [Matrix.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
      star_sum, star_mul', star_star, show ∀ (a b : n), star (A.mat b a) = A.mat a b from congrFun₂ A.property]
    rw [Finset.sum_comm]
    congr! 2
    ring⟩
  map_add' _ _ := by ext1; simp [Matrix.mul_add, Matrix.add_mul]
  map_zero' := by simp

@[simp]
lemma conj_apply_mat (B : Matrix m n α) (A : HermitianMat n α) :
    (A.conj B).mat = B * A.mat * B.conjTranspose := by
  rfl

end conj

section eigenspace

variable [Fintype n] [DecidableEq n] (A : HermitianMat n 𝕜)

instance [i : Nonempty n] : FaithfulSMul ℝ (HermitianMat n 𝕜) where
  eq_of_smul_eq_smul h := by
    simpa [RCLike.smul_re, -mat_apply] using congr(RCLike.re ($(h 1).val i.some i.some))

end eigenspace

section diagonal

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]

variable (𝕜) in
def diagonal (f : n → ℝ) : HermitianMat n 𝕜 :=
  ⟨Matrix.diagonal (f ·),
    by simp [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]⟩

end diagonal

section kronecker

open Kronecker

variable {p q : Type*}

variable [CommRing α] [StarRing α]

/-- The kronecker product of two HermitianMats, see `Matrix.kroneckerMap`. -/
def kronecker (A : HermitianMat m α) (B : HermitianMat n α) : HermitianMat (m × n) α where
  val := A.mat ⊗ₖ B.mat
  property := Matrix.kroneckerMap_IsHermitian A.H B.H

@[inherit_doc HermitianMat.kronecker]
scoped[HermitianMat] infixl:100 " ⊗ₖ " => HermitianMat.kronecker

@[simp, norm_cast]
lemma kronecker_mat (A : HermitianMat m α) (B : HermitianMat n α) :
    (A ⊗ₖ B).mat = A.mat ⊗ₖ B.mat := by
  rfl

end kronecker

section more_range_stuff

variable {d d₂ : Type*} [Fintype d] [DecidableEq d] [Fintype d₂] [DecidableEq d₂]

noncomputable instance : AddCommMonoid (HermitianMat d ℂ) :=
  inferInstance


