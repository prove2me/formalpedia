-- Prove2me | Definitions.hex_0b.hex_c5.Def_WeilConjectures_TraceFormula_GlueAffineAux
-- name    : WeilConjectures_TraceFormula_GlueAffineAux
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:57:55.605147+00:00
-- url     : https://prove2.me/theorems/0bc53081-feec-52ca-a5e6-8ebbc31c7ee4
-- title:
--   Affine space as an open of a relative projective line
-- statement:
--   Over a field $\kappa$: `lineChart d` embeds $\mathbb A^{d+1}_\kappa$ as the standard open of $\mathbb P^1$ over $\kappa[x_1,\dots,x_d]$ (via `lineIso`), and `lineBar d` $:\mathbb P^1_{\kappa[x_1..x_d]}\to\mathbb A^d_\kappa$ is proper, smooth of relative dimension 1 and geometrically integral (instances). `exists_compactification_affineSpace_aux`: $\mathbb A^d_\kappa$ is an open of a projective $\kappa$-scheme.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Definitions.hex_98.hex_d5.Def_WeilConjectures_TraceFormula_GlueProjAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine space as an open of a relative projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (κ : Type) [Field κ]

theorem exists_compactification_affineSpace_aux (d : ℕ) :
    ∃ (Y : Scheme.{0}) (cY : Y ⟶ Spec (.of κ)) (_ : IsProper cY)
      (jV : 𝔸(Fin d; Spec (.of κ)) ⟶ Y) (_ : IsOpenImmersion jV),
      jV ≫ cY = 𝔸(Fin d; Spec (.of κ)) ↘ Spec (.of κ) ∧ WeilConjectures.IsProjectiveOver κ cY := by
  cases d with
  | zero =>
    have : IsFinite (𝔸(Fin 0; Spec (.of κ)) ↘ Spec (.of κ)) := inferInstance
    exact ⟨_, _, inferInstance, 𝟙 _, inferInstance, Category.id_comp _,
      isProjectiveOver_affToSpec_zero κ⟩
  | succ N =>
    exact ⟨projectiveSpace κ (N + 1), projectiveSpace.toSpec κ (N + 1),
      WeilConjectures.isProper_of_isProjectiveOver _
        ⟨N + 1, 𝟙 _, inferInstance, Category.id_comp _⟩,
      affChart κ N, inferInstance, affChart_toSpec κ N,
      ⟨N + 1, 𝟙 _, inferInstance, Category.id_comp _⟩⟩

/-- The isomorphism `(κ[x₁, …, x_d])[X] ≅ κ[x₀, …, x_d]`. -/
abbrev lineIso (d : ℕ) :
    CommRingCat.of (Polynomial (MvPolynomial (Fin d) κ)) ≅
      CommRingCat.of (MvPolynomial (Fin (d + 1)) κ) :=
  (MvPolynomial.finSuccEquiv κ d).symm.toRingEquiv.toCommRingCatIso

/-- The open immersion of `𝔸^{d+1}_κ` into `ℙ¹` over `κ[x₁, …, x_d]`. -/
def lineChart (d : ℕ) : 𝔸(Fin (d + 1); Spec (.of κ)) ⟶ P1 (MvPolynomial (Fin d) κ) :=
  (AffineSpace.SpecIso (Fin (d + 1)) (.of κ)).hom ≫ Spec.map (lineIso κ d).hom ≫
    P1.ιU (MvPolynomial (Fin d) κ)

/-- `lineChart κ d` is an open immersion. Registered as an instance. -/
instance instIsOpenImmersionLineChart (d : ℕ) : IsOpenImmersion (lineChart κ d) := by
  unfold lineChart; infer_instance

/-- The projection `ℙ¹_{κ[x₁, …, x_d]} ⟶ 𝔸^d_κ`. -/
def lineBar (d : ℕ) : P1 (MvPolynomial (Fin d) κ) ⟶ 𝔸(Fin d; Spec (.of κ)) :=
  P1.π (MvPolynomial (Fin d) κ) ≫ (AffineSpace.SpecIso (Fin d) (.of κ)).inv

/-- `lineBar κ d` is proper. Registered as an instance. -/
instance instIsProperLineBar (d : ℕ) : IsProper (lineBar κ d) := by
  unfold lineBar; infer_instance

/-- `lineBar κ d` is geometrically integral. Registered as an instance. -/
instance geometricallyIntegral_lineBar (d : ℕ) : GeometricallyIntegral (lineBar κ d) := by
  unfold lineBar
  exact MorphismProperty.RespectsIso.postcomp (P := @GeometricallyIntegral) _ _ (by infer_instance)

/-- `lineBar κ d` is smooth of relative dimension 1. Registered as an instance. -/
instance instSmoothOfRelativeDimensionOfNatNatLineBar (d : ℕ) : SmoothOfRelativeDimension 1 (lineBar κ d) := by
  unfold lineBar
  exact (MorphismProperty.cancel_right_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mpr
    inferInstance

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

end WeilConjectures.TraceFormula.Glue


