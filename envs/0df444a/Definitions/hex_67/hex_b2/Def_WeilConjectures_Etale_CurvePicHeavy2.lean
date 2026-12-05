-- Prove2me | Definitions.hex_67.hex_b2.Def_WeilConjectures_Etale_CurvePicHeavy2
-- name    : WeilConjectures_Etale_CurvePicHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:25.053691+00:00
-- url     : https://prove2.me/theorems/67b27f89-7088-5f59-9bff-4122076d6056
-- title:
--   $H^1(X,\mathbb G_m)$ of a proper smooth curve is the divisor class group
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed, $c$ proper, $X$ quasi-compact and $K(X)$ finite over $k(T)$. `H1Gm_equiv_pic` is an additive isomorphism between the divisor class group of $K(X)/k$ (divisors modulo principal divisors) and $H^1(X_{ét},\mathbb G_m)$. This heavy companion holds this isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_14.hex_fd.Def_WeilConjectures_Etale_CurveGmHeavy3
import Definitions.hex_fe.hex_73.Def_WeilConjectures_Etale_CurvePicHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^1(X,\mathbb G_m)$ of a proper smooth curve is the divisor class group -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable [IsProper c]

variable [CompactSpace X]

variable [Algebra (RatFunc k) X.functionField] [FiniteDimensional (RatFunc k) X.functionField]

/-- The isomorphism between the divisor class group of the function field and `H^1(X, 𝔾_m)`. -/
def H1Gm_equiv_pic :
    @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c) ≃+ (Gm X).H 1 :=
  letI := ffAlg c
  (QuotientAddGroup.congr _ _ (divisorEquiv c) (map_range_divMap c)).symm.trans (H1Gm_equiv c)

end WeilConjectures.Etale


