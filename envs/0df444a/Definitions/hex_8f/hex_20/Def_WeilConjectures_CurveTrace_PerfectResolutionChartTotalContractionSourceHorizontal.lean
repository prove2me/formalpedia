-- Prove2me | Definitions.hex_8f.hex_20.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionSourceHorizontal
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionSourceHorizontal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:35.937354+00:00
-- url     : https://prove2.me/theorems/8f20f93a-e7c7-5392-98ca-f1611c407960
-- title:
--   The total homotopy against the horizontal differential of the source
-- statement:
--   A component identity for the total homotopy and the first differential of the source total complex (`source_d₁`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex
import Definitions.hex_ee.hex_50.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionIndices

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total homotopy against the horizontal differential of the source -/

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

variable (hc : ∀ i i' j j' : ℤ,
  (B.d i i').f j ≫ (h i').hom j j' = (h i).hom j j' ≫ (D.d i i').f j')

include hc in

theorem source_d₁ (i j q : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = q) :
    B.ιTotal (.up ℤ) i j q hij ≫ B.D₁ (.up ℤ) q (q + 1) ≫ hom h (q + 1) q =
      -cross h i j q hij := by
  have hs : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i + 1, j) = q + 1 := by
    change i + 1 + j = q + 1
    change i + j = q at hij
    omega
  have hk : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i + 1, j - 1) = q := by
    change i + 1 + (j - 1) = q
    change i + j = q at hij
    omega
  rw [HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.d₁_eq B (.up ℤ)
      (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) j (q + 1) hs]
  change ((1 : ℤˣ) • ((B.d i (i + 1)).f j ≫ B.ιTotal (.up ℤ) (i + 1) j (q + 1) hs)) ≫
    hom h (q + 1) q = _
  rw [one_smul, Category.assoc, ι_hom_index h (i + 1) j (q + 1) q (j - 1) hs hk,
    Linear.comp_units_smul, ← Category.assoc, hc, Category.assoc,
    Int.negOnePow_succ, Units.neg_smul]
  rfl

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


