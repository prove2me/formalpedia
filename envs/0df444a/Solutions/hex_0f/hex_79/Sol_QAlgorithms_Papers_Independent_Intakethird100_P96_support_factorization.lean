-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P96.support_factorization
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:36:26.93272+00:00
-- url     : https://prove2.me/submissions/e2c13be8-0b28-4f7c-b8dd-3739fcde6b2b

import Definitions.hex_39.hex_08.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators

open QAlgorithms.Papers.Independent.Intakethird100.P96
open QAlgorithms.Papers.Independent.Intakethird100

namespace P96SupportFactorizationAux

variable {B1 B2 : Type*} [AddCommGroup B1] [Module ℂ B1]
  [AddCommGroup B2] [Module ℂ B2]

theorem sep [FiniteDimensional ℂ B2] (t : B1 ⊗[ℂ] B2)
    (h : ∀ g : B2 →ₗ[ℂ] ℂ, P96.contractLeft g t = 0) : t = 0 := by
  classical
  let b := Module.finBasis ℂ B2
  have key : ∀ (s : B1 ⊗[ℂ] B2) i, (TensorProduct.equivFinsuppOfBasisRight b) s i =
      P96.contractLeft (b.coord i) s := by
    intro t i
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, P96.contractLeft]
    | add x y hx hy => simp [map_add, hx, hy]
  have : (TensorProduct.equivFinsuppOfBasisRight b) t = 0 := by
    ext i; rw [key, h]; rfl
  exact (TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.mp this

theorem mem_tensorSpan [FiniteDimensional ℂ B1] [FiniteDimensional ℂ B2]
    (M : Set (B1 ⊗[ℂ] B2)) (a : B1 ⊗[ℂ] B2) (ha : a ∈ M) :
    a ∈ tensorSpan (coefficientLeft M) (coefficientRight M) := by
  classical
  set P := coefficientLeft M
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective P.subtype (Submodule.ker_subtype P)
  let bP := Module.finBasis ℂ P
  let φ : Fin (Module.finrank ℂ P) → (B1 →ₗ[ℂ] ℂ) := fun i => (bP.coord i).comp q
  have hqx : ∀ x : B1, ((q x : P) : B1) = ∑ i, φ i x • (bP i : B1) := by
    intro x
    have := bP.sum_repr (q x)
    conv_lhs => rw [← this]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rfl
  let T : B1 ⊗[ℂ] B2 →ₗ[ℂ] B1 ⊗[ℂ] B2 := TensorProduct.map (P.subtype.comp q) LinearMap.id
  have hT : ∀ t, T t = ∑ i, (bP i : B1) ⊗ₜ[ℂ] P96.contractRight (φ i) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [T, TensorProduct.map_tmul, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.id_apply, hqx, TensorProduct.sum_tmul, P96.contractRight,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul]
    | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      simp [TensorProduct.tmul_add]
  have hTa : T a = a := by
    rw [← sub_eq_zero]
    apply sep
    intro g
    have hc : P96.contractLeft g a ∈ P :=
      Submodule.subset_span ⟨a, ha, g, rfl⟩
    have h1 : P96.contractLeft g (T a) = (q (P96.contractLeft g a) : B1) := by
      have : ∀ t, P96.contractLeft g (T t) = (q (P96.contractLeft g t) : B1) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [T, P96.contractLeft, map_smul]
        | add x y hx hy => simp [map_add, hx, hy]
      exact this a
    have h2 : (q (P96.contractLeft g a) : B1) = P96.contractLeft g a := by
      have := LinearMap.congr_fun hq ⟨_, hc⟩
      simpa using congrArg Subtype.val this
    rw [map_sub, h1, h2, sub_self]
  rw [← hTa, hT]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, (bP i).2, _, ?_, rfl⟩
  exact Submodule.subset_span ⟨a, ha, φ i, rfl⟩

end P96SupportFactorizationAux

open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

theorem solution {B1 B2 : Type*} [CStarAlgebra B1] [CStarAlgebra B2]
    [FiniteDimensional ℂ B1] [FiniteDimensional ℂ B2]
    (A : NonUnitalStarSubalgebra ℂ (B1 ⊗[ℂ] B2)) :
    A.toSubmodule ≤ tensorSpan (coefficientLeft (A : Set (B1 ⊗[ℂ] B2)))
      (coefficientRight (A : Set (B1 ⊗[ℂ] B2))) ∧
    tensorSpan (coefficientLeft (A : Set (B1 ⊗[ℂ] B2))) (coefficientRight (A : Set (B1 ⊗[ℂ] B2))) ≤
      tensorSpan (supportLeft (A : Set (B1 ⊗[ℂ] B2))).toSubmodule
        (supportRight (A : Set (B1 ⊗[ℂ] B2))).toSubmodule := by
  refine ⟨fun a ha => P96SupportFactorizationAux.mem_tensorSpan _ a ha, ?_⟩
  refine Submodule.span_mono ?_
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, NonUnitalStarAlgebra.subset_adjoin ℂ _ hx, y,
    NonUnitalStarAlgebra.subset_adjoin ℂ _ hy, rfl⟩

end
