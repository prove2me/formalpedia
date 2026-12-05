-- Prove2me | Definitions.hex_1f.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffine
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormAffine
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:48:47.893131+00:00
-- url     : https://prove2.me/theorems/1fdc0b1f-cf19-5084-b906-6f7eba832dbc
-- title:
--   The norm of a finite flat map of affine schemes
-- statement:
--   `chartAffineNorm f` $:\Gamma(X)\to\Gamma(Y)$ for $f$ finite flat between affine schemes, compatible with base change.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_82.hex_ae.Def_WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNormBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm of a finite flat map of affine schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The norm `Γ(X) ⟶ Γ(Y)` of a finite flat map of affine schemes. -/
def chartAffineNorm {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] [IsLocallyNoetherian Y] [IsFinite f] [Flat f] :
    Γ(X, ⊤) →* Γ(Y, ⊤) := by
  let : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  have : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩
  have : Module.Finite Γ(Y, ⊤) Γ(X, ⊤) := f.finite_appTop
  have : Module.Flat Γ(Y, ⊤) Γ(X, ⊤) := f.flat_appTop
  have : Module.FinitePresentation Γ(Y, ⊤) Γ(X, ⊤) :=
    Module.finitePresentation_of_finite _ _
  exact chartFiniteFlatNorm

set_option backward.isDefEq.respectTransparency.types false in

theorem chartAffineNorm_baseChange {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    [IsAffine X] [IsAffine Y] [IsAffine X'] [IsAffine Y']
    [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    [IsFinite f] [Flat f] [IsFinite f'] [Flat f']
    (h : IsPullback g' f' f g) (x : Γ(X, ⊤)) :
    chartAffineNorm f' (g'.appTop x) = g.appTop (chartAffineNorm f x) := by
  have hp := isPushout_appTop_of_isPullback h
  let R := Γ(Y, ⊤)
  let S := Γ(X, ⊤)
  let A := Γ(Y', ⊤)
  let B := Γ(X', ⊤)
  algebraize [f.appTop.hom, g.appTop.hom, f'.appTop.hom, g'.appTop.hom,
    g'.appTop.hom.comp f.appTop.hom]
  have : IsScalarTower R A B := .of_algebraMap_eq' <| congr($(hp.1.1).hom)
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp hp
  have : Algebra.IsPushout R A S B := Algebra.IsPushout.symm inferInstance
  have : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y'⟩
  have : Module.Finite R S := f.finite_appTop
  have : Module.Flat R S := f.flat_appTop
  have : Module.Finite A B := f'.finite_appTop
  have : Module.Flat A B := f'.flat_appTop
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation A B := Module.finitePresentation_of_finite _ _
  let e : A ⊗[R] S ≃ₐ[A] B := Algebra.IsPushout.equiv R A S B
  have he : e (1 ⊗ₜ[R] x) = g'.appTop x := by
    simp only [e, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    rfl
  change chartFiniteFlatNorm (R := A) (g'.appTop x) =
    algebraMap R A (chartFiniteFlatNorm (R := R) x)
  rw [← he, chartFiniteFlatNorm_algEquiv e, chartFiniteFlatNorm_baseChange]

end WeilConjectures.PoincareDuality.TraceFK


