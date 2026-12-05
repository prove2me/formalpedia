-- Prove2me | solution 1 for WeilConjectures.Etale.lerayLevelDiagram_comp_shriek
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:34:56.632073+00:00
-- url     : https://prove2.me/submissions/1ac7c246-6690-4c0f-8308-9a89debd4811

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
import Definitions.hex_ea.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficientsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayLevelDiagram_comp_shriek`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram forgetLerayShriek)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Leray level diagrams are stable under derived compactly supported direct image -/
theorem _root_.solution {X M Y : Scheme.{0}} (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) : LerayLevelDiagram (E ⋙ lerayShriekAb i r) := by
  intro x
  obtain ⟨n, hn, L, ⟨a⟩⟩ := hE x
  obtain ⟨b⟩ := forgetLerayShriek n i r L
  exact ⟨n, hn, _, ⟨(lerayShriekAb i r).mapIso a ≪≫ b.symm⟩⟩

end WeilConjectures.Etale
end

end
