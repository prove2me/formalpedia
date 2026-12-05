-- Prove2me | Definitions.hex_92.hex_13.Def_WeilConjectures_Etale_CurveCohomologyHeavy1
-- name    : WeilConjectures_Etale_CurveCohomologyHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:27:10.479763+00:00
-- url     : https://prove2.me/theorems/9213dcec-7a3c-5d6b-85e6-6943f29ccc84
-- title:
--   Vanishing of the cohomology of the roots of unity on a proper smooth curve in degree at least three
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper. For $n\ne 0$ invertible in $k$ and every $m\ge 0$,
--   $$H^{m+3}(X_{ét},\mu_n)=0$$
--   (`subsingleton_H_mu`), where $\mu_n$ is the kernel of $n$ on $\mathbb G_m$. This heavy companion holds the vanishing statement that the bundle on $k(T)$-algebra structures leaves aside.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_93.hex_16.Def_WeilConjectures_Etale_CurveMuHeavy1
import Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of the cohomology of the roots of unity on a proper smooth curve in degree at least three -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

include c hn in

theorem subsingleton_H_mu (m : ℕ) : Subsingleton ((mu X n).H (m + 3)) :=
  letI := ratFuncAlg c
  haveI := finiteDimensional_ratFuncAlg c
  haveI := compactSpace_of_isProper c
  H_mu_subsingleton c n hn m

end WeilConjectures.Etale


