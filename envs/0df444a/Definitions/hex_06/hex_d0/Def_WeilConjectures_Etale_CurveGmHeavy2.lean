-- Prove2me | Definitions.hex_06.hex_d0.Def_WeilConjectures_Etale_CurveGmHeavy2
-- name    : WeilConjectures_Etale_CurveGmHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:48.375397+00:00
-- url     : https://prove2.me/theorems/06d09dc6-4ed8-58c6-9e4e-66cb2ca154a0
-- title:
--   The fundamental exact sequence of $\mathbb G_m$ on a smooth curve
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed. The divisor sequence
--   $$0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\mathcal D\to 0$$
--   is a short exact sequence of abelian sheaves on $X_{ét}$ (`divSeq_shortExact`). This heavy companion holds the exactness, which the bundle defining the sequence leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e7.hex_18.Thm_WeilConjectures_Etale_divMap_exact_sections
import Theorems.hex_ae.hex_c6.Thm_WeilConjectures_Etale_exact_of_sections
import Definitions.hex_ed.hex_27.Def_WeilConjectures_Etale_CurveGmHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The fundamental exact sequence of $\mathbb G_m$ on a smooth curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

theorem divSeq_shortExact : (divSeq c).ShortExact where
  exact := WeilConjectures.Etale.exact_of_sections _ (incl_injective c) (WeilConjectures.Etale.divMap_exact_sections c)
  mono_f := mono_incl c
  epi_g := epi_divMap c

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

end WeilConjectures.Etale


