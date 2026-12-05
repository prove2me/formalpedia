-- Prove2me | Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
-- name    : WeilConjectures_Etale_RationalPointBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:34:07.157787+00:00
-- url     : https://prove2.me/theorems/b7b6f353-5d47-524b-bb9a-ed94e3b08d75
-- title:
--   Kernel of a residue-field-valued point and base change of algebra maps
-- statement:
--   - Let $B$ be an $A$-algebra, $\mathfrak p$ a prime of $A$ and $\chi\colon B\to\kappa(\mathfrak p)$ an $A$-algebra map to the residue field. Then the kernel of $\chi$ lies over $\mathfrak p$.
--   - For $A$-algebras $A_1$ and $B$, and a $B$-algebra $C$ (compatibly), the base change $A_1\otimes_AB\to A_1\otimes_AC$ of the structure map is given as a map of $A_1$-algebras.
--
--   These two items serve to replace conditions of the form "same residue field" by rational points, which are stable under base change.
-- source:
--   Elementary commutative algebra; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Kernel of a residue-field-valued point and base change of algebra maps -/

open TensorProduct

namespace WeilConjectures.Etale

universe u v w

section RatPt

lemma ker_liesOver_of_algHom {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (χ : B →ₐ[A] p.ResidueField) :
    (RingHom.ker χ.toRingHom).LiesOver p := by
  refine ⟨?_⟩
  ext a
  simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes]
  exact Ideal.algebraMap_residueField_eq_zero.symm

end RatPt

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A : Type u) (B : Type v) (C : Type w) (A₁ : Type*) [CommRing A] [CommRing B] [CommRing C]
  [CommRing A₁] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra A A₁]

/-- The base change `A₁ ⊗[A] B → A₁ ⊗[A] C` of the structure map of a `B`-algebra `C`, as a map of `A₁`-algebras. -/
noncomputable abbrev tensorMap : A₁ ⊗[A] B →ₐ[A₁] A₁ ⊗[A] C :=
  Algebra.TensorProduct.map (AlgHom.id A₁ A₁) (IsScalarTower.toAlgHom A B C)

end BaseChange

end WeilConjectures.Etale


