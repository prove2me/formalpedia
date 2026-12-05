-- Prove2me | Definitions.hex_80.hex_2c.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionSourceVertical
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionSourceVertical
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:36.631156+00:00
-- url     : https://prove2.me/theorems/802c06ec-e008-5dd3-ad89-fd0b382e64e8
-- title:
--   The total homotopy against the vertical differential of the source
-- statement:
--   A component identity for the total homotopy and the second differential of the source total complex (`source_d₂`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex
import Definitions.hex_ee.hex_50.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionIndices

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total homotopy against the vertical differential of the source -/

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

theorem source_d₂ (i j q : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = q) :
    B.ιTotal (.up ℤ) i j q hij ≫ B.D₂ (.up ℤ) q (q + 1) ≫ hom h (q + 1) q =
      (B.X i).d j (j + 1) ≫ (h i).hom (j + 1) j ≫ D.ιTotal (.up ℤ) i j q hij := by
  have hs : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j + 1) = q + 1 := by
    change i + (j + 1) = q + 1
    change i + j = q at hij
    omega
  rw [HomologicalComplex₂.ι_D₂_assoc,
    HomologicalComplex₂.d₂_eq B (.up ℤ) i (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) (q + 1) hs]
  change (i.negOnePow • ((B.X i).d j (j + 1) ≫ B.ιTotal (.up ℤ) i (j + 1) (q + 1) hs)) ≫
      hom h (q + 1) q = _
  rw [Linear.units_smul_comp, Category.assoc, ι_hom_index h i (j + 1) (q + 1) q j hs hij,
    Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


