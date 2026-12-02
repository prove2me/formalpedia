-- Prove2me | Definitions.hex_58.hex_46.Def_HodgeComputerFormal_ExteriorAlgebraCompat
-- name    : HodgeComputerFormal_ExteriorAlgebraCompat
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:54:43.332983+00:00
-- url     : https://prove2.me/theorems/5846858f-4e58-5b10-9804-25350367ac26
-- title:
--   HodgeComputer definitions: ExteriorAlgebraCompat
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_ExteriorAlgebraCompat` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Core.lean

import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.RingTheory.TensorProduct.Maps

set_option autoImplicit false

noncomputable section

open TensorProduct

/-- Two-case induction principle on tensor products (`tmul` and `add`), matching Mathlib v4.36. -/
@[elab_as_elim]
protected theorem TensorProduct.inductionOn {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add

namespace ExteriorAlgebra

section BaseChange

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
variable (S : Type*) [CommRing S] [Algebra R S]

/-- Abbreviation of base change of `ExteriorAlgebra.ι`. -/
abbrev baseChangeι : S ⊗[R] M →ₗ[S] S ⊗[R] ExteriorAlgebra R M :=
  (ExteriorAlgebra.ι R).baseChange S

lemma baseChangeι_mul_add_swap (x y : S ⊗[R] M) :
    baseChangeι R M S x * baseChangeι R M S y + baseChangeι R M S y * baseChangeι R M S x = 0 := by
  refine TensorProduct.induction_on x (by simp) (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · refine TensorProduct.induction_on y (by simp) (fun c d ↦ ?_) (fun u v hu hv ↦ ?_)
    · simp [Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_add_mul_swap, mul_comm,
        ← TensorProduct.tmul_add]
    · simpa [map_add, add_mul, mul_add, add_assoc, add_left_comm, add_comm] using
        congrArg₂ (· + ·) hu hv
  · simpa [map_add, add_mul, mul_add, add_assoc, add_left_comm, add_comm] using
      congrArg₂ (· + ·) hu hv

lemma baseChangeι_sq_zero (x : S ⊗[R] M) : baseChangeι R M S x * baseChangeι R M S x = 0 := by
  refine TensorProduct.induction_on x (by simp) (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · simp [ExteriorAlgebra.baseChangeι, Algebra.TensorProduct.tmul_mul_tmul]
  · simp only [map_add, mul_add, add_mul, add_left_comm, add_assoc]
    simp [hu, hv, ExteriorAlgebra.baseChangeι_mul_add_swap R M S u v]

/-- The exterior algebra map from `ExteriorAlgebra S (S ⊗[R] M)` to `S ⊗[R] ExteriorAlgebra R M`. -/
def baseChangeExteriorAlgebraToTensor :
    ExteriorAlgebra S (S ⊗[R] M) →ₐ[S] S ⊗[R] ExteriorAlgebra R M :=
  ExteriorAlgebra.lift S
    ⟨ExteriorAlgebra.baseChangeι R M S, ExteriorAlgebra.baseChangeι_sq_zero R M S⟩

/-- Auxiliary construction for `ExteriorAlgebra.baseChangeEquivForward`. -/
def baseChangeEquivForwardAux : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra S (S ⊗[R] M) :=
  ExteriorAlgebra.lift R
    ⟨((ExteriorAlgebra.ι S).restrictScalars R).comp (TensorProduct.mk R S M 1), fun m ↦ by simp⟩

/-- Forward map of `ExteriorAlgebra.baseChangeEquiv`. -/
def baseChangeEquivForward : S ⊗[R] ExteriorAlgebra R M →ₐ[S] ExteriorAlgebra S (S ⊗[R] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (baseChangeEquivForwardAux R M S) (fun s y ↦ by
    simp [Algebra.commute_algebraMap_left])

lemma baseChangeEquiv_leftInverse :
    (baseChangeExteriorAlgebraToTensor R M S).comp (baseChangeEquivForward R M S) =
      AlgHom.id S _ := by
  ext m
  simp [baseChangeEquivForward, baseChangeEquivForwardAux, baseChangeExteriorAlgebraToTensor]

lemma baseChangeEquivForward_rightInverse :
    (baseChangeEquivForward R M S).comp (baseChangeExteriorAlgebraToTensor R M S) =
      AlgHom.id S _ := by
  ext m
  simp [baseChangeEquivForward, baseChangeEquivForwardAux, baseChangeExteriorAlgebraToTensor]

/-- Exterior algebra behaves well with respect to base change. -/
def baseChangeEquiv : S ⊗[R] ExteriorAlgebra R M ≃ₐ[S] ExteriorAlgebra S (S ⊗[R] M) where
  __ := baseChangeEquivForward R M S
  invFun := baseChangeExteriorAlgebraToTensor R M S
  left_inv x := AlgHom.congr_fun (baseChangeEquiv_leftInverse R M S) x
  right_inv x := AlgHom.congr_fun (baseChangeEquivForward_rightInverse R M S) x

lemma baseChangeEquiv_apply (s : S) (m : M) :
    baseChangeEquiv R M S (s ⊗ₜ[R] ι R m) = ι S (s ⊗ₜ[R] m) := by
  rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  simp [baseChangeEquiv, baseChangeEquivForward, baseChangeEquivForwardAux]

lemma baseChangeEquiv_symm_apply (s : S) (m : M) :
    (baseChangeEquiv R M S).symm (ι S (s ⊗ₜ[R] m)) = (s ⊗ₜ[R] ι R m) := by
  simp [baseChangeEquiv, baseChangeExteriorAlgebraToTensor]

end BaseChange

section Product

universe u

variable (R : Type u) [CommRing R]
variable (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Auxiliary linear map for lifting to a morphism from `ExteriorAlgebra R (M × N)`. -/
private def prodEquivTensorForwardAux :
    (M × N) →ₗ[R] ((fun (i : ℕ) => ⋀[R]^i M) ᵍ⊗[R] (fun (i : ℕ) => ⋀[R]^i N)) :=
  (GradedTensorProduct.includeLeft _ _).toLinearMap.comp ((ι R).comp (LinearMap.fst R M N)) +
    (GradedTensorProduct.includeRight _ _).toLinearMap.comp ((ι R).comp (LinearMap.snd R M N))

variable {M N} in
private lemma prodEquivTensorForwardAux_apply_mul (m : M × N) :
    (prodEquivTensorForwardAux R M N) m * (prodEquivTensorForwardAux R M N) m = 0 := by
  let a : ⋀[R]^1 M := ⟨ι R m.1, by simp⟩
  let b : ⋀[R]^1 N := ⟨ι R m.2, by simp⟩
  have h : prodEquivTensorForwardAux R M N m = a.val ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] b.val := rfl
  rw [h, add_mul, mul_add, mul_add, GradedTensorProduct.tmul_one_mul_coe_tmul,
    GradedTensorProduct.tmul_one_mul_one_tmul, GradedTensorProduct.tmul_coe_mul_coe_tmul,
    GradedTensorProduct.tmul_coe_mul_one_tmul]
  simp [a, b, mul_one, one_mul, Units.neg_smul, one_smul, GradedTensorProduct.tmul,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]

/-- Forward map for `ExteriorAlgebra.prodEquivTensor`. -/
def prodEquivTensorForward :
    ExteriorAlgebra R (M × N) →ₐ[R] ((fun (i : ℕ) => ⋀[R]^i M) ᵍ⊗[R] (fun (i : ℕ) => ⋀[R]^i N)) :=
  ExteriorAlgebra.lift R ⟨prodEquivTensorForwardAux R M N, prodEquivTensorForwardAux_apply_mul R⟩

lemma prodEquivTensorForward_ι_apply (m : M × N) :
    prodEquivTensorForward R M N (ι R m) = ι R m.1 ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] ι R m.2 := by
  simp [prodEquivTensorForward, lift_ι_apply, prodEquivTensorForwardAux]

section Anticomm

variable {M : Type*} [AddCommGroup M] [Module R M]

lemma ι_mul_ιMulti_anticomm {j : ℕ} (z : M) (v : Fin j → M) :
    ι R z * ιMulti R j v = ((-1 : ℤˣ) ^ j) • (ιMulti R j v * ι R z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hzw : ι R z * ι R (v 0) = -(ι R (v 0) * ι R z) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap z (v 0))
    rw [ιMulti_succ_apply, ← mul_assoc, hzw, neg_mul, mul_assoc, ih (Matrix.vecTail v),
      mul_smul_comm, pow_add, pow_one, mul_smul, Units.neg_smul, one_smul, smul_neg,
      mul_assoc]

lemma ιMulti_mul_ιMulti_anticomm {i j : ℕ} (u : Fin i → M) (v : Fin j → M) :
    ιMulti R i u * ιMulti R j v = ((-1 : ℤˣ) ^ (j * i)) • (ιMulti R j v * ιMulti R i u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail u), mul_smul_comm, ← mul_assoc,
      ι_mul_ιMulti_anticomm, smul_mul_assoc, smul_smul, ← pow_add, Nat.mul_succ, mul_assoc]

end Anticomm

variable {M N} in
lemma map_inl_inr_anticomm (i j : ℕ) (a : ⋀[R]^i M) (b : ⋀[R]^j N) :
    (map (LinearMap.inl R M N)) a * (map (LinearMap.inr R M N)) b =
      (-1) ^ (j * i) • ((map (LinearMap.inr R M N)) b * (map (LinearMap.inl R M N)) a) := by
  have amem : a.1 ∈ ⋀[R]^i M := a.2
  have bmem : b.1 ∈ ⋀[R]^j N := b.2
  rw [← (Submodule.ext_iff.mp (ιMulti_span_fixedDegree R _))] at amem bmem
  refine Submodule.span_induction₂ (p := fun x y hx hy ↦
    (map (LinearMap.inl R M N)) x * (map (LinearMap.inr R M N)) y =
      (-1) ^ (j * i) • ((map (LinearMap.inr R M N)) y * (map (LinearMap.inl R M N)) x))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ amem bmem
  · rintro x y ⟨mx, rfl⟩ ⟨my, rfl⟩
    rw [map_apply_ιMulti, map_apply_ιMulti]
    exact ιMulti_mul_ιMulti_anticomm R _ _
  all_goals simp +contextual [add_mul, mul_add]

/-- Inverse map for `ExteriorAlgebra.prodEquivTensor`. -/
def prodEquivTensorInverse :
    ((fun (i : ℕ) => ⋀[R]^i M) ᵍ⊗[R] (fun (i : ℕ) => ⋀[R]^i N)) →ₐ[R] ExteriorAlgebra R (M × N) :=
  GradedTensorProduct.lift _ _ (ExteriorAlgebra.map (LinearMap.inl R M N))
    (ExteriorAlgebra.map (LinearMap.inr R M N)) (map_inl_inr_anticomm R)

lemma prodEquivTensorInverse_ι_tmul_one (m : M) :
    prodEquivTensorInverse R M N (ι R m ᵍ⊗ₜ[R] 1) = ι R (m, 0) := by
  simp [prodEquivTensorInverse]

lemma prodEquivTensorInverse_one_tmul_ι (n : N) :
    prodEquivTensorInverse R M N (1 ᵍ⊗ₜ[R] ι R n) = ι R (0, n) := by
  simp [prodEquivTensorInverse]

attribute [local simp] prodEquivTensorForward_ι_apply
attribute [local simp] prodEquivTensorInverse_ι_tmul_one prodEquivTensorInverse_one_tmul_ι

lemma prodEquivTensor_inverse_comp_forward :
    (prodEquivTensorInverse R M N).comp (prodEquivTensorForward R M N) = AlgHom.id R _ := by
  ext m
  · simp [prodEquivTensorForward_ι_apply, GradedTensorProduct.tmul]
  · simp [prodEquivTensorForward_ι_apply, GradedTensorProduct.tmul]

lemma prodEquivTensor_forward_comp_inverse :
    (prodEquivTensorForward R M N).comp (prodEquivTensorInverse R M N) = AlgHom.id R _ := by
  ext
  · simp
  · simp

/-- Equivalence `ExteriorAlgebra R (M × N) ≃ₐ[R] ExteriorAlgebra R M ᵍ⊗ ExteriorAlgebra R N`. -/
def prodEquivTensor :
    ExteriorAlgebra R (M × N) ≃ₐ[R] ((fun (i : ℕ) => ⋀[R]^i M) ᵍ⊗[R] (fun (i : ℕ) => ⋀[R]^i N)) :=
  AlgEquiv.ofAlgHom (prodEquivTensorForward R M N) (prodEquivTensorInverse R M N)
    (prodEquivTensor_forward_comp_inverse R M N) (prodEquivTensor_inverse_comp_forward R M N)

lemma prodEquivTensor_symm_apply_tmul_ιMulti (i j : ℕ) (m : Fin i → M) (n : Fin j → N) :
    (prodEquivTensor R M N).symm (ιMulti R i m ᵍ⊗ₜ[R] ιMulti R j n) =
      ιMulti R (i + j) (Fin.append (LinearMap.inl R M N ∘ m) (LinearMap.inr R M N ∘ n)) := by
  simp [prodEquivTensor, prodEquivTensorInverse, ExteriorAlgebra.ιMulti_mul_ιMulti]

lemma prodEquivTensor_symm_tmul (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N) :
    (prodEquivTensor R M N).symm (a ᵍ⊗ₜ[R] b) =
      map (LinearMap.inl R M N) a * map (LinearMap.inr R M N) b :=
  rfl

end Product

end ExteriorAlgebra


