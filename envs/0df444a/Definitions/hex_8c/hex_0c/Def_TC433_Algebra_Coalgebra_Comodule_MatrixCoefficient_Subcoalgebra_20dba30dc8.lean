-- Prove2me | Definitions.hex_8c.hex_0c.Def_TC433_Algebra_Coalgebra_Comodule_MatrixCoefficient_Subcoalgebra_20dba30dc8
-- name    : TC433_Algebra_Coalgebra_Comodule_MatrixCoefficient_Subcoalgebra_20dba30dc8
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T11:11:04.065783+00:00
-- url     : https://prove2.me/theorems/8c0cb7e4-515d-4366-a0d0-5d212076de67
-- title:
--   TauCeti: Algebra / Coalgebra / Comodule / MatrixCoefficient / Subcoalgebra
-- statement:
--   Compatibility port of the definitions and proved supporting lemmas in TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Subcoalgebra for the concrete CFSG catalog. This module does not assert the classification theorem.
-- source:
--   https://github.com/TauCetiProject/TauCeti/blob/6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380/TauCeti/Algebra/Coalgebra/Comodule/MatrixCoefficient/Subcoalgebra.lean

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Definitions.hex_ab.hex_69.Def_TC433_Algebra_Coalgebra_Comodule_MatrixCoefficient_Comul_f968995038
public import Definitions.hex_36.hex_4c.Def_TC433_Algebra_Coalgebra_Comodule_MatrixCoefficient_Finite_7b6e6efeb5
public import Definitions.hex_ef.hex_a5.Def_TC433_Algebra_Coalgebra_Subcoalgebra_Basic_d62e61045f

/-!
# The coefficient subcoalgebra of a finite free comodule

Expanding the comultiplication of a matrix coefficient in a finite basis `(eᵢ)` gives

```text
Δ(c(φ, m)) = ∑ i, c(φ, eᵢ) ⊗ c(eⁱ, m).
```

Consequently, over a commutative semiring, the matrix-coefficient submodule of a finite free
comodule is finite and stable under comultiplication, and hence defines a finite subcoalgebra.

## Main declarations

* `TauCeti.Comodule.matrixCoefficientSubcoalgebra`: the coefficient subcoalgebra of a finite
  free comodule.
* `TauCeti.Comodule.matrixCoefficientSubcoalgebra_finite`: its underlying module is finite.
* `TauCeti.Comodule.matrixCoefficientSubcoalgebra_le_iff`: its universal property.

## References

This is the standard coefficient-coalgebra construction; see Sweedler, *Hopf Algebras*,
Chapter 2.
-/

public section
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct
open TensorProduct Module

namespace TauCeti.Comodule

universe u v w x

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The subcoalgebra spanned by the matrix coefficients of a finite free comodule. -/
noncomputable def matrixCoefficientSubcoalgebra [Module.Free R M] [Module.Finite R M] :
    Subcoalgebra R C :=
  Subcoalgebra.ofSubmodule
    (matrixCoefficientSubmodule (R := R) (C := C) (M := M)) <| by
      intro c hc
      let D := matrixCoefficientSubmodule (R := R) (C := C) (M := M)
      -- Fold the carrier into `D` and expose the tensor-inclusion range required by
      -- `Subcoalgebra.ofSubmodule`.
      change Coalgebra.comul (R := R) (A := C) c ∈
        LinearMap.range (TensorProduct.map D.subtype D.subtype)
      rw [TensorProduct.range_mapIncl]
      apply
        (matrixCoefficientSubmodule_le
          (P := (Submodule.map₂ (TensorProduct.mk R C C) D D).comap
            (Coalgebra.comul (R := R) (A := C))) ?_) hc
      intro φ m
      rw [Submodule.mem_comap]
      rw [comul_matrixCoefficient_eq_sum (Module.Free.chooseBasis R M)]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.apply_mem_map₂ _
          (matrixCoefficient_mem_submodule (R := R) (C := C) φ
            (Module.Free.chooseBasis R M i))
          (matrixCoefficient_mem_submodule (R := R) (C := C)
            ((Module.Free.chooseBasis R M).coord i) m)

-- The body of `matrixCoefficientSubcoalgebra` is deliberately not exposed, so the two
-- characteristic lemmas below are written `(rfl)` rather than `rfl`: the parentheses opt out of
-- exporting the definitional equality, which downstream modules do not need and which these
-- lemmas themselves replace.

/-- The underlying submodule of the coefficient subcoalgebra is the matrix-coefficient
submodule. -/
@[simp]
theorem matrixCoefficientSubcoalgebra_toSubmodule [Module.Free R M] [Module.Finite R M] :
    (matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M)).toSubmodule =
      matrixCoefficientSubmodule (R := R) (C := C) (M := M) :=
  (rfl)

/-- The underlying module of the coefficient subcoalgebra of a finite free comodule is finite. -/
instance matrixCoefficientSubcoalgebra_finite [Module.Free R M] [Module.Finite R M] :
    Module.Finite R
      (matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M)).toSubmodule := by
  rw [matrixCoefficientSubcoalgebra_toSubmodule]
  infer_instance

/-- Membership in the coefficient subcoalgebra is membership in the matrix-coefficient
submodule. -/
@[simp]
theorem mem_matrixCoefficientSubcoalgebra [Module.Free R M] [Module.Finite R M] {c : C} :
    c ∈ matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M) ↔
      c ∈ matrixCoefficientSubmodule (R := R) (C := C) (M := M) :=
  (Iff.rfl)

/-- Every matrix coefficient belongs to the coefficient subcoalgebra.

This is not a `simp` lemma: `mem_matrixCoefficientSubcoalgebra` and
`matrixCoefficient_mem_submodule` already discharge the goal, and tagging it would make it
`simpNF`-redundant. -/
theorem matrixCoefficient_mem_subcoalgebra
    [Module.Free R M] [Module.Finite R M] (φ : Module.Dual R M) (m : M) :
    matrixCoefficient (R := R) (C := C) φ m ∈
      matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M) :=
  mem_matrixCoefficientSubcoalgebra.2
    (matrixCoefficient_mem_submodule (R := R) (C := C) φ m)

/-- The coefficient subcoalgebra is the smallest subcoalgebra containing all matrix
coefficients. -/
theorem matrixCoefficientSubcoalgebra_le
    [Module.Free R M] [Module.Finite R M] {D : Subcoalgebra R C}
    (hD : ∀ (φ : Module.Dual R M) (m : M),
      matrixCoefficient (R := R) (C := C) φ m ∈ D) :
    matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M) ≤ D := by
  intro c hc
  rw [mem_matrixCoefficientSubcoalgebra] at hc
  rw [← Subcoalgebra.mem_toSubmodule]
  exact matrixCoefficientSubmodule_le (R := R) (C := C)
    (fun φ m => Subcoalgebra.mem_toSubmodule.2 (hD φ m)) hc

/-- The coefficient subcoalgebra is contained in a subcoalgebra exactly when that
subcoalgebra contains every matrix coefficient. -/
theorem matrixCoefficientSubcoalgebra_le_iff
    [Module.Free R M] [Module.Finite R M] {D : Subcoalgebra R C} :
    matrixCoefficientSubcoalgebra (R := R) (C := C) (M := M) ≤ D ↔
      ∀ (φ : Module.Dual R M) (m : M),
        matrixCoefficient (R := R) (C := C) φ m ∈ D := by
  exact
    ⟨fun hD φ m => hD (matrixCoefficient_mem_subcoalgebra (R := R) (C := C) φ m),
      matrixCoefficientSubcoalgebra_le (R := R) (C := C) (M := M)⟩

end TauCeti.Comodule


