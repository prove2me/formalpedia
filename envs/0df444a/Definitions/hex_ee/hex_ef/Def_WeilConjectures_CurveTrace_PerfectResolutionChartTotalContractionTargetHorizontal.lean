-- Prove2me | Definitions.hex_ee.hex_ef.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionTargetHorizontal
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionTargetHorizontal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:36.804158+00:00
-- url     : https://prove2.me/theorems/eeef0040-b6e4-533a-be8e-554647628528
-- title:
--   The total homotopy against the horizontal differential of the target
-- statement:
--   A component identity for the total homotopy and the first differential of the target total complex (`target_d₁`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex
import Definitions.hex_ee.hex_50.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionIndices

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total homotopy against the horizontal differential of the target -/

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

theorem target_d₁ (i j q : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = q) :
    B.ιTotal (.up ℤ) i j q hij ≫ hom h q (q - 1) ≫ D.D₁ (.up ℤ) (q - 1) q =
      cross h i j q hij := by
  have hk : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j - 1) = q - 1 := by
    change i + (j - 1) = q - 1
    change i + j = q at hij
    omega
  rw [ι_hom_index_assoc h i j q (q - 1) (j - 1) hij hk,
    Linear.units_smul_comp, Category.assoc, HomologicalComplex₂.ι_D₁]
  rw [HomologicalComplex₂.d₁_eq D (.up ℤ)
    (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) (j - 1) q (by
      change i + 1 + (j - 1) = q
      change i + j = q at hij
      omega)]
  change i.negOnePow • ((h i).hom j (j - 1) ≫ ((1 : ℤˣ) •
    ((D.d i (i + 1)).f (j - 1) ≫ _))) = _
  rw [one_smul]
  rfl

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


