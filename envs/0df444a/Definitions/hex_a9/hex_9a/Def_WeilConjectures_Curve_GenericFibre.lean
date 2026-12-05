-- Prove2me | Definitions.hex_a9.hex_9a.Def_WeilConjectures_Curve_GenericFibre
-- name    : WeilConjectures_Curve_GenericFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:48:47.856487+00:00
-- url     : https://prove2.me/theorems/a99a3283-25e9-5555-9932-487d8dad2b20
-- title:
--   The generic fibre $K\otimes_AB$ of an étale map of domains is a finite separable field extension and the fraction field of $B$
-- statement:
--   Let $A\to B$ be an étale map of integral domains and $K=\operatorname{Frac}A$.
--   - $A\to B$ is injective (flatness), and the multiplicative set $A\setminus0$ maps into the nonzerodivisors of $B$.
--   - $L=K\otimes_AB$ is the localization of $B$ at the image of $A\setminus0$; it is a field.
--   - $L$ is finite and separable over $K$ (two instances), and $L$ is a fraction field of $B$.
--
--   Geometrically: the generic fibre of an integral affine étale $\operatorname{Spec}B\to\operatorname{Spec}A$ is $\operatorname{Spec}L$.
--
--   **Formalization Note.** The $B$-algebra structure on $K\otimes_AB$ and the field structure are recorded as local abbreviations `rightAlg` and `genericField`. The instances are named `finite_genericFibre` and `isSeparable_genericFibre`.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic fibre $K\otimes_AB$ of an étale map of domains is a finite separable field extension and the fraction field of $B$ -/

open TensorProduct

namespace WeilConjectures.Curve

variable {A B K : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  [Algebra.Etale A B] [Field K] [Algebra A K] [IsFractionRing A K]

variable (A B) in

lemma injective_algebraMap_of_flat : Function.Injective (algebraMap A B) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  have hreg : IsSMulRegular A a := fun x y hxy ↦ by
    simp only [smul_eq_mul] at hxy
    exact mul_left_cancel₀ h0 hxy
  have := hreg.of_flat (S := B)
  have h1 : (algebraMap A B a) • (1 : B) = (algebraMap A B a) • (0 : B) := by
    rw [ha, zero_smul, smul_zero]
  exact one_ne_zero (this h1)

/-- The `B`-algebra structure on `K ⊗[A] B` through the right factor. -/
noncomputable abbrev rightAlg : Algebra B (K ⊗[A] B) :=
  Algebra.TensorProduct.rightAlgebra (R := A) (A := K) (B := B)

attribute [local instance] rightAlg

variable (A B K) in

lemma isLocalization_genericFibre :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (K ⊗[A] B) :=
  (Algebra.isLocalization_iff_isPushout (nonZeroDivisors A) K).mpr inferInstance

variable (A B) in
lemma algebraMapSubmonoid_le :
    Algebra.algebraMapSubmonoid B (nonZeroDivisors A) ≤ nonZeroDivisors B := by
  rintro _ ⟨a, ha, rfl⟩
  have ha' : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact fun h ↦ ha' (injective_algebraMap_of_flat A B (h.trans (map_zero _).symm))

variable (A B K) in

theorem isField_genericFibre : IsField (K ⊗[A] B) := by
  have := isLocalization_genericFibre A B K
  have : IsDomain (K ⊗[A] B) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (K ⊗[A] B) (algebraMapSubmonoid_le A B)
  have : Module.Finite K (K ⊗[A] B) := Algebra.FormallyUnramified.finite_of_free K _
  exact (Algebra.IsIntegral.isField_iff_isField (R := K) (S := K ⊗[A] B)
    (algebraMap K _).injective).mp (Field.toIsField K)

/-- The field structure on the generic fibre `K ⊗[A] B`. -/
noncomputable abbrev genericField : Field (K ⊗[A] B) := (isField_genericFibre A B K).toField

attribute [local instance] genericField

instance finite_genericFibre : Module.Finite K (K ⊗[A] B) := Algebra.FormallyUnramified.finite_of_free K _

instance isSeparable_genericFibre : Algebra.IsSeparable K (K ⊗[A] B) := Algebra.FormallyUnramified.isSeparable K _

variable (A B K) in

theorem isFractionRing_genericFibre : IsFractionRing B (K ⊗[A] B) := by
  have := isLocalization_genericFibre A B K
  refine IsLocalization.of_le (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) _
    (algebraMapSubmonoid_le A B) fun b hb ↦ ?_
  rw [isUnit_iff_ne_zero]
  intro h
  have hinj : Function.Injective (algebraMap B (K ⊗[A] B)) :=
    IsLocalization.injective (K ⊗[A] B) (algebraMapSubmonoid_le A B)
  exact nonZeroDivisors.ne_zero hb (hinj (h.trans (map_zero _).symm))

end WeilConjectures.Curve


