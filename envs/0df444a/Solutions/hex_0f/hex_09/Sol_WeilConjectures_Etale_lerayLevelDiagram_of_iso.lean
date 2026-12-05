-- Prove2me | solution 1 for WeilConjectures.Etale.lerayLevelDiagram_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:34:57.481153+00:00
-- url     : https://prove2.me/submissions/d4d6901f-e320-496e-be16-53d1998e6446

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayLevelDiagram_of_iso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open WeilConjectures.CurveTrace.CoefficientComplex WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Leray level diagrams are stable under isomorphism -/
theorem _root_.solution {X : Scheme.{0}} {D : Type*} [Category* D]
    {E E' : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)} (e : E ≅ E')
    (hE : LerayLevelDiagram E) : LerayLevelDiagram E' := by
  intro x
  obtain ⟨n, hn, L, ⟨a⟩⟩ := hE x
  exact ⟨n, hn, L, ⟨(e.app x).symm ≪≫ a⟩⟩

end WeilConjectures.Etale
end

end
