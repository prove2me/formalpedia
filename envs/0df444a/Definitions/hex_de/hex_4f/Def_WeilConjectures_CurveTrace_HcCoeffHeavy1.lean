-- Prove2me | Definitions.hex_de.hex_4f.Def_WeilConjectures_CurveTrace_HcCoeffHeavy1
-- name    : WeilConjectures_CurveTrace_HcCoeffHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:42.347774+00:00
-- url     : https://prove2.me/theorems/de4f7f3b-4201-502e-b724-2d78d1824ad7
-- title:
--   Cohomology of a curve vanishes in degrees at least three
-- statement:
--   For a proper smooth curve over an algebraically closed field and $n$ invertible, $H^{m+3}(X,\mathbb Z/n)=0$ (`subsingleton_H_const`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.11 (tag 03RT): torsion cohomology of a finite type scheme of dimension 1 over an algebraically closed field vanishes in degrees ≥ 3, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_13.Def_WeilConjectures_Etale_CurveCohomologyHeavy1
import Definitions.hex_65.hex_ee.Def_WeilConjectures_CurveTrace_HcCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of a curve vanishes in degrees at least three -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

include c hn in

theorem subsingleton_H_const (m : ℕ) : Subsingleton ((const X (zmodAb.{0} n)).H (m + 3)) :=
  have := subsingleton_H_mu c n hn m
  (HConstMuEquiv c n hn (m + 3)).toEquiv.subsingleton

end Curve

end WeilConjectures.CurveTrace


