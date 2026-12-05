-- Prove2me | Definitions.hex_d5.hex_86.Def_WeilConjectures_Etale_CurveMuHeavy2
-- name    : WeilConjectures_Etale_CurveMuHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:35.342764+00:00
-- url     : https://prove2.me/theorems/d586b77b-202c-5975-91a6-db7f2f5f651e
-- title:
--   $H^1(X,\mu_n)$ of a proper smooth curve as the $n$-torsion of the divisor class group
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper; $n\ne 0$ invertible in $k$, $X$ quasi-compact, $K(X)$ finite over $k(T)$. `H1mu_equiv_pic` is an additive isomorphism $H^1(X_{ét},\mu_n)\cong\operatorname{Pic}[n]$, where $\operatorname{Pic}$ is the divisor class group of $K(X)/k$. This heavy companion holds this isomorphism.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_b2.Def_WeilConjectures_Etale_CurvePicHeavy2
import Definitions.hex_74.hex_9a.Def_WeilConjectures_Etale_CurveMu

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^1(X,\mu_n)$ of a proper smooth curve as the $n$-torsion of the divisor class group -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

/-- The isomorphism between `H^1(X, μ_n)` and the `n`-torsion of the divisor class group. -/
def H1mu_equiv_pic :
    (mu X n).H 1 ≃+ (nsmulAddMonoidHom (α := @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c))
      n).ker :=
  (H1mu_equiv c n hn).trans (((H1Gm_equiv_pic c).symm.addSubgroupMap _).trans
    (AddEquiv.addSubgroupCongr (map_ker_nsmul _ n)))

end WeilConjectures.Etale


