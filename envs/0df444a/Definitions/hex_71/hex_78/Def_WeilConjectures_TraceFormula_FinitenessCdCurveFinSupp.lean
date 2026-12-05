-- Prove2me | Definitions.hex_71.hex_78.Def_WeilConjectures_TraceFormula_FinitenessCdCurveFinSupp
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveFinSupp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:55.694821+00:00
-- url     : https://prove2.me/theorems/71784c8b-2ae4-56fc-b1fb-506f58a08240
-- title:
--   Sheaves supported on a set of points
-- statement:
--   `SuppIn T S`: the sheaf $T$ has trivial sections on every étale $V\to X$ whose image avoids $S$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints
import Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves supported on a set of points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

/-- The sheaf has trivial sections over every étale `V` whose image avoids `S`. -/
def SuppIn (T : SmallEtaleAbelianSheaf X) (S : Set X) : Prop :=
  ∀ V : X.Etale, (∀ v, V.hom v ∉ S) → Subsingleton (ToType (T.obj.obj (op V)))

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

end WeilConjectures.TraceFormula.Finiteness


