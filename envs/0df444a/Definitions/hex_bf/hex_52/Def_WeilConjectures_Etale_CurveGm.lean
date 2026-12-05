-- Prove2me | Definitions.hex_bf.hex_52.Def_WeilConjectures_Etale_CurveGm
-- name    : WeilConjectures_Etale_CurveGm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:04.580562+00:00
-- url     : https://prove2.me/theorems/bf5247a3-00b1-5f8d-8ef1-b39a08805ff8
-- title:
--   The divisor sequence of $\mathbb G_m$ on a smooth curve
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed. `divSeq c` is the short complex of abelian sheaves on $X_{ét}$
--   $$\mathbb G_{m,X}\longrightarrow j_*\mathbb G_{m,\eta}\xrightarrow{\ \operatorname{div}\ }\mathcal D,$$
--   where $j:\operatorname{Spec}K(X)\to X$ is the generic point and $\mathcal D$ the étale divisor sheaf (finitely supported integer functions on rational points). Its exactness is proved in the heavy companions.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_17.Def_WeilConjectures_Etale_DivisorEpi
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The divisor sequence of $\mathbb G_m$ on a smooth curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

/-- The short complex `𝔾_m → j_* 𝔾_{m,η} → D` given by inclusion and the divisor map. -/
abbrev divSeq : ShortComplex (SmallEtaleAbelianSheaf X) :=
  ShortComplex.mk (incl X) (divMap c) (incl_comp_divMap c)

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

end WeilConjectures.Etale


