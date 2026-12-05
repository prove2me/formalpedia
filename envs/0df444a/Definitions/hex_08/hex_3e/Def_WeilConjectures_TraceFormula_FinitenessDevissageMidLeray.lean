-- Prove2me | Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidLeray
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:14:32.215707+00:00
-- url     : https://prove2.me/theorems/083ec80e-fdc4-55fd-8acd-a251194a99ef
-- title:
--   Homology of an exact functor applied to a complex
-- statement:
--   For an additive functor preserving homology, `homologyMapExactIso`: $H^n(F(K))\cong F(H^n(K))$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Homology of an exact functor applied to a complex -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

/-- `H^n(F K) ≅ F(H^n K)` for a functor `F` preserving homology. -/
def homologyMapExactIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (K : CochainComplex C ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex _).obj K).homology n ≅ F.obj (K.homology n) :=
  (K.sc n).mapHomologyIso F

end WeilConjectures.TraceFormula.Finiteness


