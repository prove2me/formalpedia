-- Prove2me | Definitions.hex_bb.hex_6d.Def_WeilConjectures_CurveTrace_HcCoeffHeavy3
-- name    : WeilConjectures_CurveTrace_HcCoeffHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:33.685341+00:00
-- url     : https://prove2.me/theorems/bb6d72af-4055-5c55-a18d-a5a0a04d68e6
-- title:
--   $H^2$ of a curve with finite constant coefficients is finite
-- statement:
--   For a proper smooth curve over an algebraically closed field and $n$ invertible, $H^2(X,\mathbb Z/n)$ is finite (`finite_H_const_two`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ): cohomology of $\mu_n$ on a smooth projective curve over an algebraically closed field, p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Definitions.hex_65.hex_ee.Def_WeilConjectures_CurveTrace_HcCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^2$ of a curve with finite constant coefficients is finite -/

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

theorem finite_H_const_two : Finite ((const X (zmodAb.{0} n)).H 2) :=
  ((HConstMuEquiv c n hn 2).trans (HigherDirectImage.Curve.H2muEquivZMod c n hn)).toEquiv.finite_iff.2
    inferInstance

end Curve

end WeilConjectures.CurveTrace


