-- Prove2me | Definitions.hex_7f.hex_8f.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionVerticalReadback
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionVerticalReadback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:35.539148+00:00
-- url     : https://prove2.me/theorems/7f8fc094-afd7-51b9-a40e-3d1c401bcf13
-- title:
--   The vertical part of the total differential
-- statement:
--   On a summand of the total complex, the second differential is $(-1)^i$ times the vertical differential (`ι_D₂_pred`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex
import Definitions.hex_ee.hex_50.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionIndices

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The vertical part of the total differential -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe v u
namespace WeilConjectures.CurveTrace.ResolutionChart.TotalContraction
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] [Preadditive C]
  (D : HomologicalComplex₂ C (.up ℤ) (.up ℤ)) [D.HasTotal (.up ℤ)]

theorem ι_D₂_pred (i j q : ℤ) (hij : i + j = q) (hk : i + (j - 1) = q - 1) :
    D.ιTotal (.up ℤ) i (j - 1) (q - 1) hk ≫ D.D₂ (.up ℤ) (q - 1) q =
      i.negOnePow • ((D.X i).d (j - 1) j ≫ D.ιTotal (.up ℤ) i j q hij) := by
  rw [HomologicalComplex₂.ι_D₂, HomologicalComplex₂.d₂_eq D (.up ℤ) i
    (show (ComplexShape.up ℤ).Rel (j - 1) j from by change j - 1 + 1 = j; omega) q hij]
  rfl

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


