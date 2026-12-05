-- Prove2me | Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
-- name    : WeilConjectures_Etale_CurveCohomologyHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:42.664346+00:00
-- url     : https://prove2.me/theorems/e9ba6042-8a1f-5f12-afb8-408b80f007cb
-- title:
--   $H^1$ of $\mathbb G_m$ and of $\mu_n$ on a proper smooth curve via the Picard group of the function field
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper; $\operatorname{Pic}$ denotes the divisor class group of the function field $K(X)$ over $k$ (`AlgebraicCurve.Pic`).
--   - `picEquivH1Gm`: an additive isomorphism $\operatorname{Pic}\cong H^1(X_{ét},\mathbb G_m)$.
--   - `H1muEquivPic`: for $n\ne 0$ invertible in $k$, an additive isomorphism $H^1(X_{ét},\mu_n)\cong\operatorname{Pic}[n]$, the $n$-torsion subgroup.
--
--   This heavy companion holds these two isomorphisms, which the bundle on $k(T)$-algebra structures leaves aside.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_86.Def_WeilConjectures_Etale_CurveMuHeavy2
import Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^1$ of $\mathbb G_m$ and of $\mu_n$ on a proper smooth curve via the Picard group of the function field -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

/-- The isomorphism between the divisor class group of the function field and `H^1(X, 𝔾_m)`. -/
def picEquivH1Gm : @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c) ≃+ (Gm X).H 1 :=
  letI := ratFuncAlg c
  haveI := finiteDimensional_ratFuncAlg c
  haveI := compactSpace_of_isProper c
  H1Gm_equiv_pic c

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

/-- The isomorphism between `H^1(X, μ_n)` and the `n`-torsion of the divisor class group. -/
def H1muEquivPic :
    (mu X n).H 1 ≃+ (nsmulAddMonoidHom (α := @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c))
      n).ker :=
  letI := ratFuncAlg c
  haveI := finiteDimensional_ratFuncAlg c
  haveI := compactSpace_of_isProper c
  H1mu_equiv_pic c n hn

end WeilConjectures.Etale


