-- Prove2me | Definitions.hex_49.hex_05.Def_WeilConjectures_CurveTrace_TwistConstantCompositum
-- name    : WeilConjectures_CurveTrace_TwistConstantCompositum
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:11.685683+00:00
-- url     : https://prove2.me/theorems/49053ae3-6508-5eee-ad1b-a43dcc6e4715
-- title:
--   Compositum of a function field with a finite field of constants
-- statement:
--   Let $k$ be a perfect field, $F_0\subseteq F$ fields over $k$, $K$ a $k$-algebra acting on $F$ compatibly, and $E\subseteq K$ an intermediate field over $k$, finite. `constantCompositum E` is the subfield $F_0(E)$ of $F$ generated over $F_0$ by the image of $E$, with the $k$-algebra map `constantsToCompositum` from $E$; it is finite-dimensional and separable over $F_0$.
-- source:
--   Auxiliary material of this formalization (field theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.SeparableClosure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compositum of a function field with a finite field of constants -/

noncomputable section
set_option autoImplicit false
open IntermediateField
namespace WeilConjectures.CurveTrace.Twist
variable {k K F₀ F : Type*} [Field k] [PerfectField k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra k K] [Algebra k F] [Algebra F₀ F] [Algebra K F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] (E : IntermediateField k K)

/-- The compositum `F₀(E)` inside `F`. -/
abbrev constantCompositum := adjoin F₀ (Set.range (algebraMap E F))

/-- The `k`-algebra map `E → F₀(E)`. -/
def constantsToCompositum : E →ₐ[k] constantCompositum (F₀ := F₀) (F := F) E where
  toRingHom := (algebraMap E F).codRestrict _ (fun a => subset_adjoin F₀ _ ⟨a, rfl⟩)
  commutes' a := by
    apply Subtype.ext
    change algebraMap E F (algebraMap k E a) = algebraMap k F a
    exact (IsScalarTower.algebraMap_apply k E F a).symm

variable [Finite E]

theorem constantCompositum_finiteDimensional :
    FiniteDimensional F₀ (constantCompositum (F₀ := F₀) (F := F) E) := by
  letI : Module.Finite k E := Module.Finite.of_finite
  letI : Algebra.IsIntegral k E := Algebra.IsIntegral.of_finite k E
  letI : Finite (Set.range (algebraMap E F)) := (Set.finite_range (algebraMap E F)).to_subtype
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨a, rfl⟩
  have h : IsIntegral k (algebraMap E F a) :=
    (Algebra.IsIntegral.isIntegral a).map (IsScalarTower.toAlgHom k E F)
  exact h.tower_top

theorem constantCompositum_isSeparable :
    Algebra.IsSeparable F₀ (constantCompositum (F₀ := F₀) (F := F) E) := by
  apply (IntermediateField.isSeparable_adjoin_iff_isSeparable F₀ F).2
  rintro _ ⟨a, rfl⟩
  have h : IsSeparable k (algebraMap E F a) :=
    (Algebra.IsSeparable.isSeparable k a).map (IsScalarTower.toAlgHom k E F)
      (algebraMap E F).injective
  exact h.tower_top F₀
end WeilConjectures.CurveTrace.Twist


