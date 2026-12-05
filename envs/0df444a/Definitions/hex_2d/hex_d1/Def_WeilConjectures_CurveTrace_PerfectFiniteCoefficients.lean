-- Prove2me | Definitions.hex_2d.hex_d1.Def_WeilConjectures_CurveTrace_PerfectFiniteCoefficients
-- name    : WeilConjectures_CurveTrace_PerfectFiniteCoefficients
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:44.198726+00:00
-- url     : https://prove2.me/theorems/2dd151b9-3a72-5c32-822c-6e15bb84241b
-- title:
--   Finiteness of $H^q$ is closed under extensions
-- statement:
--   For a short exact sequence of étale sheaves, if $H^q$ of the outer terms is finite, so is $H^q$ of the middle term.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.4 (tag 0A5C): the statements of Situation 83.1 pass to extensions, p. 154. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_16.Def_WeilConjectures_CurveTrace_HcCurve
import Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness of $H^q$ is closed under extensions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

theorem finite_H_middle {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
    (q : ℕ) [Finite (S.X₁.H q)] [Finite (S.X₃.H q)] : Finite (S.X₂.H q) := by
  have : Finite (Sheaf.H.map S.f q).range :=
    Finite.of_surjective _ (Sheaf.H.map S.f q).rangeRestrict_surjective
  have : Finite (Sheaf.H.map S.g q).ker := by rwa [← map_f_range hS q]
  have : Finite (Sheaf.H.map S.g q).range := Subtype.finite
  exact finite_of_finite_ker_range (Sheaf.H.map S.g q)

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

end WeilConjectures.CurveTrace


