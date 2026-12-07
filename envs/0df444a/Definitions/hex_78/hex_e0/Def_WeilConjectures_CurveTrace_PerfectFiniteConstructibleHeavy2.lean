-- Prove2me | Definitions.hex_78.hex_e0.Def_WeilConjectures_CurveTrace_PerfectFiniteConstructibleHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectFiniteConstructibleHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:12:53.90122+00:00
-- url     : https://prove2.me/theorems/78e0b71c-65fb-5edc-a77c-eed813429e51
-- title:
--   Constructible sheaves on a proper curve have finite cohomology
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed. For a constructible torsion sheaf $F$ killed by $n$ invertible in $k$, $H^q(X,F)$ is finite (`finite_H_constructible`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC): for a torsion sheaf on a separated finite type scheme of dimension $\le1$ over an algebraically closed field, $H^q=0$ for $q>2$ and $H^q$ is finite for constructible coefficients prime to the characteristic, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_52.hex_3d.Thm_WeilConjectures_CurveTrace_exists_open_lcc_constructible
import Definitions.hex_2a.hex_9b.Def_WeilConjectures_CurveTrace_PerfectFiniteConstructibleHeavy1
import Definitions.hex_f1.hex_27.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible sheaves on a proper curve have finite cohomology -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

include c in

theorem finite_H_constructible (F : SmallEtaleAbelianSheaf X) (hF : IsConstructibleTorsion F)
    (n : ℕ) (hn : (n : k) ≠ 0) (hnF : n • 𝟙 F = 0) (q : ℕ) : Finite (F.H q) := by
  obtain ⟨U, hU, hlcc⟩ := WeilConjectures.CurveTrace.exists_open_lcc_constructible hF
  exact finite_H_of_open_lcc c F U hU hlcc (finitePointSections_of_constructible hF) n hn hnF q

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace


