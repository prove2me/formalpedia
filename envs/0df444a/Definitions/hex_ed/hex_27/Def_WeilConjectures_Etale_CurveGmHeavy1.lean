-- Prove2me | Definitions.hex_ed.hex_27.Def_WeilConjectures_Etale_CurveGmHeavy1
-- name    : WeilConjectures_Etale_CurveGmHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:42.214831+00:00
-- url     : https://prove2.me/theorems/ed272a4f-370e-5468-b8a8-eeb7351e7b88
-- title:
--   The divisor map of a smooth curve is an epimorphism of étale sheaves
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed. The divisor map $j_*\mathbb G_{m,\eta}\to\mathcal D$ is an epimorphism of abelian sheaves on $X_{ét}$ (`epi_divMap`). This heavy companion holds this statement, which the bundle defining the divisor sequence leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Theorems.hex_10.hex_e7.Thm_WeilConjectures_Etale_isLocallySurjective_divMap
import Definitions.hex_bf.hex_52.Def_WeilConjectures_Etale_CurveGm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The divisor map of a smooth curve is an epimorphism of étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

include c in
theorem epi_divMap : Epi (divMap c) :=
  (Sheaf.isLocallySurjective_iff_epi' Ab.{1} (divMap c)).mp (WeilConjectures.Etale.isLocallySurjective_divMap c)

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

end WeilConjectures.Etale


