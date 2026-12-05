-- Prove2me | Definitions.hex_75.hex_8e.Def_WeilConjectures_HigherDirectImage_CurveFibrePic
-- name    : WeilConjectures_HigherDirectImage_CurveFibrePic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:06:53.085676+00:00
-- url     : https://prove2.me/theorems/758ef14d-0948-55cd-b331-ccc9f7a023d6
-- title:
--   $\operatorname{Pic}^0$ is divisible
-- statement:
--   For a curve over an algebraically closed field $k$ and $n$ invertible in $k$, $\operatorname{Pic}^0$ is $n$-divisible.
--
--   **Formalization Note.** This file uses the separately published statements `AlgebraicCurve.Pic0.exists_jacobianPack_of_isAlgClosed` and `AlgebraicCurve.Pic0.exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero` (imported as statements).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
import Definitions.hex_37.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveFibreCoh
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\operatorname{Pic}^0$ is divisible -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale AlgebraicCurve

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

omit [IsProper c] in

theorem pic0_divisible_of_natCast_ne_zero (n : ℕ) (hn0 : n ≠ 0) (hn : (n : k) ≠ 0) :
    letI := ffAlg c
    ∀ x : Pic0 k X.functionField, ∃ y, n • y = x := by
  letI := ffAlg c
  haveI := WeilConjectures.isCurveOver_functionField c
  have hfg := exists_transcendental_finiteDimensional c
  obtain ⟨J, cJ, hsm, hpr, hconn, mul, pts, hadd⟩ :=
    Pic0.exists_jacobianPack_of_isAlgClosed k X.functionField hfg
  exact fun x ↦ Pic0.exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero k X.functionField hfg J cJ
    hsm hpr hconn mul pts hadd n hn0 hn x

end Curve

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

end WeilConjectures.HigherDirectImage.Curve


