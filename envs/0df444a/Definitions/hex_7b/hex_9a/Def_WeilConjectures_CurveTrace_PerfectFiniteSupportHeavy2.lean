-- Prove2me | Definitions.hex_7b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:07.830883+00:00
-- url     : https://prove2.me/theorems/7b9acb23-170d-58f1-ae07-5881d1e56aa2
-- title:
--   Finite cohomology for sheaves supported on finitely many closed points
-- statement:
--   In the same setting every $H^q$ of such a sheaf is finite (`finite_H_of_suppIn`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.5 (tag 0A5D): the statements of Situation 83.1 pass to pushforwards along finite morphisms, p. 154. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a9.hex_80.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_suppIn
import Definitions.hex_ca.hex_66.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite cohomology for sheaves supported on finitely many closed points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

include c in

theorem finite_H_of_suppIn (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({x} : Set X))
    (T : SmallEtaleAbelianSheaf X) (hT : SuppIn T S) (hpt : FinitePointSections T) (q : ℕ) :
    Finite (T.H q) := by
  rcases q with _ | q
  · exact finite_H_zero_of_suppIn c S hS T hT hpt
  · have := WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_suppIn c S hS T hT q
    exact Finite.of_subsingleton

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace


