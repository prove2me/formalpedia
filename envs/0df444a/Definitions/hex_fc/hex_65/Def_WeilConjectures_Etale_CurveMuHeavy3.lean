-- Prove2me | Definitions.hex_fc.hex_65.Def_WeilConjectures_Etale_CurveMuHeavy3
-- name    : WeilConjectures_Etale_CurveMuHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:27:25.257114+00:00
-- url     : https://prove2.me/theorems/fc6527c4-af59-5981-8f16-c4c2742a0012
-- title:
--   $H^2(X,\mu_n)$ of a proper smooth curve as the divisor class group modulo $n$
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper; $n\ne 0$ invertible in $k$, $X$ quasi-compact, $K(X)$ finite over $k(T)$. `H2mu_equiv_pic` is an additive isomorphism $\operatorname{Pic}/n\operatorname{Pic}\cong H^2(X_{ét},\mu_n)$. This heavy companion holds this isomorphism.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_93.hex_16.Def_WeilConjectures_Etale_CurveMuHeavy1
import Definitions.hex_67.hex_b2.Def_WeilConjectures_Etale_CurvePicHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^2(X,\mu_n)$ of a proper smooth curve as the divisor class group modulo $n$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

/-- The isomorphism between the divisor class group modulo `n` and `H^2(X, μ_n)`. -/
def H2mu_equiv_pic :
    (@AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c) ⧸
      (nsmulAddMonoidHom (α := @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c)) n).range) ≃+
      (mu X n).H 2 :=
  (QuotientAddGroup.congr _ _ (H1Gm_equiv_pic c) (map_range_nsmul _ n)).trans (H2mu_equiv c n hn)

end WeilConjectures.Etale


