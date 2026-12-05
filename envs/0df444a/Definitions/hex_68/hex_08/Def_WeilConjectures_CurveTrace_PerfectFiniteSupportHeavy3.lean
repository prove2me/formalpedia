-- Prove2me | Definitions.hex_68.hex_08.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy3
-- name    : WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:46:25.861715+00:00
-- url     : https://prove2.me/theorems/68087b32-259a-5ba4-9bdc-302da6a7d9d4
-- title:
--   Constructible sheaves on a field have finite global sections
-- statement:
--   For a constructible torsion sheaf on $\operatorname{Spec}K$, $H^0$ is finite (`finite_H_zero_constructible_field`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW): constructible sheaves, finite locally constant on the strata of a finite partition, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_53.hex_41.Thm_WeilConjectures_CurveTrace_lcc_constructible_field
import Definitions.hex_7c.hex_a9.Def_WeilConjectures_CurveTrace_LccPushHeavy
import Definitions.hex_82.hex_f3.Def_WeilConjectures_CurveTrace_LccTrivializationHeavy
import Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible sheaves on a field have finite global sections -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

theorem finite_H_zero_constructible_field {K : Type} [Field K]
    {F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of K))}
    (hF : IsConstructibleTorsion F) : Finite (F.H 0) := by
  let T := TrivializingCover.chooseOfLcc (WeilConjectures.CurveTrace.lcc_constructible_field hF)
  have : Finite (ToType T.M) := T.finiteM
  exact Finite.of_injective _ T.toCoeff_injective

variable {X : Scheme.{0}}

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace


