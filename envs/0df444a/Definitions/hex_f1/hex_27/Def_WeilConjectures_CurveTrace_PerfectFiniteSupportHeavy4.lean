-- Prove2me | Definitions.hex_f1.hex_27.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy4
-- name    : WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:01:14.292392+00:00
-- url     : https://prove2.me/theorems/f127e436-5a29-56c1-b6a0-13de03c73272
-- title:
--   Constructible sheaves have finite sections at closed points
-- statement:
--   A constructible torsion sheaf satisfies `FinitePointSections` (`finitePointSections_of_constructible`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW): constructible sheaves, finite locally constant on the strata of a finite partition, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Definitions.hex_68.hex_08.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible sheaves have finite sections at closed points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

theorem finitePointSections_of_constructible {F : SmallEtaleAbelianSheaf X}
    (hF : IsConstructibleTorsion F) : FinitePointSections F :=
  fun _ _ => finite_H_zero_constructible_field (FiniteFields.Etale.isConstructibleTorsion_pullback _ hF)

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace


