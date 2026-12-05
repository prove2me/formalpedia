-- Prove2me | Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
-- name    : WeilConjectures_CurveSetup
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:40.394822+00:00
-- url     : https://prove2.me/theorems/51aebf7c-3457-523f-8286-b78c4545a3f6
-- title:
--   From a smooth projective geometrically irreducible curve to its function field
-- statement:
--   Let $k$ be a field and $f:X\to\operatorname{Spec}k$ smooth of relative dimension $1$ and geometrically irreducible.
--   - $f$ is geometrically integral (`geometricallyIntegral_of_curve`).
--   - If moreover $f$ is proper, $X$ is integral (`isIntegral_of_curve`).
--   - If $X$ is integral, its function field is a function field of one variable over $k$ in the sense of `AlgebraicCurve.IsCurveOver` (`isCurveOver_functionField`).
--
--   **Formalization Note.** Each step quotes a published theorem.
-- source:
--   Hartshorne, Algebraic Geometry, II.6 and III.10; each step quotes a published theorem; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.Finsupp.SMul
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From a smooth projective geometrically irreducible curve to its function field -/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures
attribute [local instance] MvPolynomial.gradedAlgebra

section Integral

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

theorem geometricallyIntegral_of_curve [SmoothOfRelativeDimension 1 f]
    [GeometricallyIrreducible f] : GeometricallyIntegral f := by
  have := AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected f
  exact AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyConnected f

theorem isIntegral_of_curve [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    [IsProper f] : IsIntegral X := by
  have := geometricallyIntegral_of_curve f
  exact AlgebraicGeometry.isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral f

theorem isCurveOver_functionField [IsIntegral X] [SmoothOfRelativeDimension 1 f] :
    letI := (AlgebraicCurve.baseToFunctionField f).toAlgebra
    AlgebraicCurve.IsCurveOver k X.functionField :=
  letI := (AlgebraicCurve.baseToFunctionField f).toAlgebra
  AlgebraicCurve.isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
    f (RingEquiv.refl _) fun _ ↦ rfl

end Integral

end WeilConjectures


