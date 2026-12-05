-- Prove2me | Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology
-- name    : WeilConjectures_Etale_CurveCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:49.553566+00:00
-- url     : https://prove2.me/theorems/37b8aacf-1454-5fd8-b554-118cb9aebbd7
-- title:
--   The function field of a proper smooth curve is finite over a rational function field
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper. `ratFuncAlg c` is an algebra structure of the function field $K(X)$ over the rational function field $k(T)$ (a chosen one, from `exists_finiteDimensional_ratFunc`), for which $K(X)$ is a finite-dimensional $k(T)$-vector space (`finiteDimensional_ratFuncAlg`).
-- source:
--   Auxiliary construction of this formalization (a function field of transcendence degree one is finite over $k(T)$), no specific source checked. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_9a.Def_WeilConjectures_Etale_CurveMu
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The function field of a proper smooth curve is finite over a rational function field -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

/-- A chosen structure of `RatFunc k`-algebra on the function field of `X` making it finite-dimensional. -/
def ratFuncAlg : Algebra (RatFunc k) X.functionField :=
  (exists_finiteDimensional_ratFunc c).choose

lemma finiteDimensional_ratFuncAlg :
    letI := ratFuncAlg c
    FiniteDimensional (RatFunc k) X.functionField :=
  (exists_finiteDimensional_ratFunc c).choose_spec

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

end WeilConjectures.Etale


