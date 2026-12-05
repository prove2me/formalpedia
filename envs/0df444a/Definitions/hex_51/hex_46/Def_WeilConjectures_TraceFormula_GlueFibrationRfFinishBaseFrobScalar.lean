-- Prove2me | Definitions.hex_51.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFrobScalar
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFrobScalar
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:23:11.07784+00:00
-- url     : https://prove2.me/theorems/5146019c-484d-5c33-aa01-a55d27801cd6
-- title:
--   Coefficient functors preserve zero morphisms
-- statement:
--   Pullback and pushforward of $\mathbb Z/n$-sheaves preserve zero morphisms (instances).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6a.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coefficient functors preserve zero morphisms -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option maxHeartbeats 400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pullback of `ℤ/n`-sheaves preserves zero morphisms. Registered as an instance. -/
instance coefficientPullback_preservesZeroMorphisms (n : ℕ) {A B : Scheme.{0}} (f : A ⟶ B) :
    (coefficientPullback n f).PreservesZeroMorphisms := by
  letI := coefficientPullback_additive n f
  exact Functor.preservesZeroMorphisms_of_additive _

/-- Pushforward of `ℤ/n`-sheaves preserves zero morphisms. Registered as an instance. -/
instance coefficientPushforward_preservesZeroMorphisms (n : ℕ) {A B : Scheme.{0}} (f : A ⟶ B) :
    (CoefficientFibre.coefficientPushforward n f).PreservesZeroMorphisms := by
  letI := CoefficientFibre.coefficientPushforward_additive n f
  exact Functor.preservesZeroMorphisms_of_additive _

end WeilConjectures.TraceFormula.Glue


