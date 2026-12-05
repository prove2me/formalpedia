-- Prove2me | Definitions.hex_da.hex_21.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionHomotopy
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionHomotopy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:02.973154+00:00
-- url     : https://prove2.me/theorems/da21e2da-b908-5e48-bbd4-36eaadcf85ab
-- title:
--   Homotopies of double complexes induce homotopies of totals
-- statement:
--   `totalHomotopy h hc`: rowwise homotopies $h_i$ between maps $f,g$ of double complexes, compatible with the horizontal differentials, induce a homotopy between the maps of total complexes.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex
import Definitions.hex_8f.hex_20.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionSourceHorizontal
import Definitions.hex_80.hex_2c.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionSourceVertical
import Definitions.hex_ee.hex_ef.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionTargetHorizontal
import Definitions.hex_ac.hex_46.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionTargetVertical

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Homotopies of double complexes induce homotopies of totals -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe v u
namespace WeilConjectures.CurveTrace.ResolutionChart.TotalContraction
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {B D : HomologicalComplex₂ C (.up ℤ) (.up ℤ)}
  [B.HasTotal (.up ℤ)] [D.HasTotal (.up ℤ)] {f g : B ⟶ D}
  (h : ∀ i : ℤ, Homotopy (f.f i) (g.f i))
  (hc : ∀ i i' j j' : ℤ,
    (B.d i i').f j ≫ (h i').hom j j' = (h i).hom j j' ≫ (D.d i i').f j')

/-- The homotopy of totals induced by compatible rowwise homotopies. -/
def totalHomotopy : Homotopy
    (HomologicalComplex₂.total.map f (.up ℤ)) (HomologicalComplex₂.total.map g (.up ℤ)) where
  hom := hom h
  zero := hom_zero h
  comm q := by
    rw [dNext_eq (hom h) (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl),
      prevD_eq (hom h) (show (ComplexShape.up ℤ).Rel (q - 1) q from by
        change q - 1 + 1 = q
        omega)]
    apply HomologicalComplex₂.total.hom_ext (K := B)
    intro i j hij
    simp only [HomologicalComplex₂.total_d, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc, HomologicalComplex₂.ιTotal_map]
    rw [source_d₁ h hc i j q hij, source_d₂ h i j q hij,
      target_d₁ h i j q hij, target_d₂ h i j q hij]
    have hrow := (h i).comm j
    rw [dNext_eq (h i).hom (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl),
      prevD_eq (h i).hom (show (ComplexShape.up ℤ).Rel (j - 1) j from by
        change j - 1 + 1 = j
        omega)] at hrow
    have hr := congrArg
      (fun k => k ≫ D.ιTotal (.up ℤ) i j q hij) hrow
    simp only [Preadditive.add_comp, Category.assoc] at hr
    rw [hr]
    abel

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


