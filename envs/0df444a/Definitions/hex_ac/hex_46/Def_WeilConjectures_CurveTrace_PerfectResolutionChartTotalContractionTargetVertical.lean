-- Prove2me | Definitions.hex_ac.hex_46.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionTargetVertical
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionTargetVertical
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:24.099658+00:00
-- url     : https://prove2.me/theorems/ac4695b0-1075-57a0-a97b-c830341424f8
-- title:
--   The total homotopy against the vertical differential of the target
-- statement:
--   A component identity for the total homotopy and the second differential of the target total complex (`target_d₂`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex
import Definitions.hex_7f.hex_8f.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionVerticalReadback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total homotopy against the vertical differential of the target -/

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

theorem target_d₂ (i j q : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = q) :
    B.ιTotal (.up ℤ) i j q hij ≫ hom h q (q - 1) ≫ D.D₂ (.up ℤ) (q - 1) q =
      (h i).hom j (j - 1) ≫ (D.X i).d (j - 1) j ≫ D.ιTotal (.up ℤ) i j q hij := by
  have hk : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j - 1) = q - 1 := by
    change i + (j - 1) = q - 1
    change i + j = q at hij
    omega
  rw [ι_hom_index_assoc h i j q (q - 1) (j - 1) hij hk,
    Linear.units_smul_comp, Category.assoc, ι_D₂_pred D i j q hij hk,
    Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


