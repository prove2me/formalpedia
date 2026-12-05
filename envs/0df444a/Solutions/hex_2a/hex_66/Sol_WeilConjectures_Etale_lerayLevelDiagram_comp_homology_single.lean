-- Prove2me | solution 1 for WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:34:54.843737+00:00
-- url     : https://prove2.me/submissions/5b316beb-005f-4921-90fa-a557683ba8c8

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single`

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
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram exactPlusHomologyNatIso exactPlusSingleNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Leray level diagrams are stable under taking a cohomology sheaf placed in degree zero -/
theorem _root_.solution {X : Scheme.{0}} {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (m : ℤ) :
    LerayLevelDiagram (E ⋙ DerivedCategory.Plus.homologyFunctor _ m ⋙
      DerivedCategory.Plus.singleFunctor _ 0) := by
  intro x
  obtain ⟨n, hn, L, ⟨a⟩⟩ := hE x
  let M := (DerivedCategory.Plus.homologyFunctor (Sheaves X n) m).obj L
  exact ⟨n, hn, (DerivedCategory.Plus.singleFunctor (Sheaves X n) 0).obj M,
    ⟨(DerivedCategory.Plus.singleFunctor _ 0).mapIso
      ((DerivedCategory.Plus.homologyFunctor _ m).mapIso a ≪≫
        (exactPlusHomologyNatIso (forgetFunctor X n) m).app L) ≪≫
      ((exactPlusSingleNatIso (forgetFunctor X n) 0).app M).symm⟩⟩

end WeilConjectures.Etale
end

end
