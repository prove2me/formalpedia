-- Prove2me | Definitions.hex_04.hex_0d.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionBasic
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalContractionBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:05.524634+00:00
-- url     : https://prove2.me/theorems/040d61b5-d3e4-588c-8f0a-94353cfc3a4e
-- title:
--   Components on the total complex of a family of row homotopies between maps of bicomplexes
-- statement:
--   Let $f,g:B\to D$ be maps of bicomplexes (indexed by $\mathbb Z\times\mathbb Z$) having total complexes, and $h_i$ a homotopy between $f_i$ and $g_i$ for each row $i$. `hom h q r`: $\mathrm{Tot}(B)^q\to\mathrm{Tot}(D)^r$ sends the summand $B^{i,j}$ to $(-1)^i\,h_i$ followed by the inclusion of $D^{i,r-i}$; it vanishes unless $r+1=q$.
--
--   No claim is made here that these components form a homotopy of total complexes.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.TotalComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Components on the total complex of a family of row homotopies between maps of bicomplexes -/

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

/-- The map `Tot(B)^q ⟶ Tot(D)^r` assembled from the row homotopies with the sign `(-1)^i`. -/
def hom (q r : ℤ) : (B.total (.up ℤ)).X q ⟶ (D.total (.up ℤ)).X r :=
  B.totalDesc (fun i j _ => i.negOnePow •
    ((h i).hom j (r - i) ≫ D.ιTotal (.up ℤ) i (r - i) r (by change i + (r - i) = r; omega)))

@[reassoc]
theorem ι_hom (i j q r : ℤ) (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = q) :
    B.ιTotal (.up ℤ) i j q hij ≫ hom h q r = i.negOnePow •
      ((h i).hom j (r - i) ≫ D.ιTotal (.up ℤ) i (r - i) r (by change i + (r - i) = r; omega)) := by
  rw [hom, HomologicalComplex₂.ι_totalDesc]

theorem hom_zero (q r : ℤ) (hqr : ¬ (ComplexShape.up ℤ).Rel r q) : hom h q r = 0 := by
  apply HomologicalComplex₂.total.hom_ext (K := B)
  intro i j hij
  rw [ι_hom, comp_zero]
  have hz : ¬ (ComplexShape.up ℤ).Rel (r - i) j := by
    intro he
    apply hqr
    change r + 1 = q
    change (r - i) + 1 = j at he
    change i + j = q at hij
    omega
  rw [(h i).zero j (r - i) hz, zero_comp, smul_zero]

end WeilConjectures.CurveTrace.ResolutionChart.TotalContraction


