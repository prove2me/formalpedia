-- Prove2me | Definitions.hex_ee.hex_50.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionIndices
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionIndices
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:38.315459+00:00
-- url     : https://prove2.me/theorems/ee500354-8ecb-54ee-97d3-cba51a05f263
-- title:
--   Components of a homotopy on the total complex of a bicomplex
-- statement:
--   Given bicomplexes $B$, $D$ and a family of row homotopies $h_i$, the induced map of total complexes has components $(-1)^i h_i$ on each summand $B^{i,j}$ (`ι_hom_index`); the cross terms (`cross`) record the horizontal contributions.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex
import Definitions.hex_04.hex_0d.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Components of a homotopy on the total complex of a bicomplex -/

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

@[reassoc]
theorem ι_hom_index (i j q r k : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = q)
    (hk : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, k) = r) :
    B.ιTotal (.up ℤ) i j q hij ≫ hom h q r =
      i.negOnePow • ((h i).hom j k ≫ D.ιTotal (.up ℤ) i k r hk) := by
  have hr : r - i = k := by change i + k = r at hk; omega
  subst k
  exact ι_hom h i j q r hij

def cross (i j q : ℤ) (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = q) :
    (B.X i).X j ⟶ (D.total (.up ℤ)).X q :=
  i.negOnePow • ((h i).hom j (j - 1) ≫ (D.d i (i + 1)).f (j - 1) ≫
    D.ιTotal (.up ℤ) (i + 1) (j - 1) q (by
      change i + 1 + (j - 1) = q
      change i + j = q at hij
      omega))

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


