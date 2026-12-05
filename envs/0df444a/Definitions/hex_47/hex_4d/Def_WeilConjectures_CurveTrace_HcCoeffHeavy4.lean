-- Prove2me | Definitions.hex_47.hex_4d.Def_WeilConjectures_CurveTrace_HcCoeffHeavy4
-- name    : WeilConjectures_CurveTrace_HcCoeffHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:34.721974+00:00
-- url     : https://prove2.me/theorems/474db9a9-8d70-5d44-9e14-30a99d1d2714
-- title:
--   All cohomology groups of a curve with finite constant coefficients are finite
-- statement:
--   For a proper smooth curve over an algebraically closed field and $n$ invertible, $H^i(X,\mathbb Z/n)$ is finite for every $i$ (`finite_H_const`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ): cohomology of $\mu_n$ on a smooth projective curve over an algebraically closed field, p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_7e.hex_70.Thm_WeilConjectures_CurveTrace_finite_H_const_one
import Definitions.hex_de.hex_4f.Def_WeilConjectures_CurveTrace_HcCoeffHeavy1
import Definitions.hex_bb.hex_6d.Def_WeilConjectures_CurveTrace_HcCoeffHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # All cohomology groups of a curve with finite constant coefficients are finite -/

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

theorem finite_H_const (i : ℕ) : Finite ((const X (zmodAb.{0} n)).H i) := by
  rcases i with _ | _ | _ | m
  · exact finite_H_const_zero n
  · exact WeilConjectures.CurveTrace.finite_H_const_one c n hn
  · exact finite_H_const_two c n hn
  · have := subsingleton_H_const c n hn m
    exact Finite.of_subsingleton

end Curve

end WeilConjectures.CurveTrace


