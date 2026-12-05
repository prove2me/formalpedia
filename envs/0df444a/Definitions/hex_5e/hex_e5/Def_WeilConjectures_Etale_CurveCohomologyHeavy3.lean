-- Prove2me | Definitions.hex_5e.hex_e5.Def_WeilConjectures_Etale_CurveCohomologyHeavy3
-- name    : WeilConjectures_Etale_CurveCohomologyHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:30:15.403876+00:00
-- url     : https://prove2.me/theorems/5ee5260a-a88e-5d49-81f3-b17f391fdcb3
-- title:
--   $H^2$ of $\mu_n$ on a proper smooth curve as $\operatorname{Pic}/n$
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper. For $n\ne 0$ invertible in $k$, `picQuotEquivH2mu` is an additive isomorphism
--   $$\operatorname{Pic}/n\operatorname{Pic}\;\cong\;H^2(X_{ét},\mu_n),$$
--   where $\operatorname{Pic}$ is the divisor class group of the function field (the class group of all degrees, not $\operatorname{Pic}^0$). This heavy companion holds this isomorphism, which the bundle on $k(T)$-algebra structures leaves aside.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fc.hex_65.Def_WeilConjectures_Etale_CurveMuHeavy3
import Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^2$ of $\mu_n$ on a proper smooth curve as $\operatorname{Pic}/n$ -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

/-- The isomorphism between the divisor class group modulo `n` and `H^2(X, μ_n)`. -/
def picQuotEquivH2mu :
    (@AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c) ⧸
      (nsmulAddMonoidHom (α := @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c)) n).range) ≃+
      (mu X n).H 2 :=
  letI := ratFuncAlg c
  haveI := finiteDimensional_ratFuncAlg c
  haveI := compactSpace_of_isProper c
  H2mu_equiv_pic c n hn

end WeilConjectures.Etale


