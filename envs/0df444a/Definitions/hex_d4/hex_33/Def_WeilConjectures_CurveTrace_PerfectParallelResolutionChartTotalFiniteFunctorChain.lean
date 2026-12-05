-- Prove2me | Definitions.hex_d4.hex_33.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorChain
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorChain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:40.063327+00:00
-- url     : https://prove2.me/theorems/d433b2f5-9505-545c-86cb-ae21c47446d2
-- title:
--   An additive functor commutes with totalization of bicomplexes
-- statement:
--   For an additive functor $F$ and a bicomplex $B$, there is a canonical map from the total complex of $F(B)$ to $F$ of the total complex of $B$, equal to $F$ on each summand (`ι_comparison`) and natural in $B$ (`comparison_naturality`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Definitions.hex_0e.hex_03.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An additive functor commutes with totalization of bicomplexes -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe v₁ v₂ u₁ u₂
namespace WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
  (B : HomologicalComplex₂ C (.up ℤ) (.up ℤ))
  [B.HasTotal (.up ℤ)] [(mapped F B).HasTotal (.up ℤ)]

def comparison : (mapped F B).total (.up ℤ) ⟶
    (F.mapHomologicalComplex (.up ℤ)).obj (B.total (.up ℤ)) where
  f := comparisonComponent F B
  comm' q r hqr := by
    have hr : q + 1 = r := hqr
    subst r
    apply HomologicalComplex₂.total.hom_ext (K := mapped F B)
    intro i j hij
    change i + j = q at hij
    change _ ≫ (comparisonComponent F B q ≫ F.map ((B.total (.up ℤ)).d q (q + 1))) = _
    calc
      _ = F.map (B.ιTotal (.up ℤ) i j q hij ≫ (B.total (.up ℤ)).d q (q + 1)) := by
        rw [Functor.map_comp, ι_comparisonComponent_assoc]
      _ = F.map (B.d₁ (.up ℤ) i j (q + 1)) + F.map (B.d₂ (.up ℤ) i j (q + 1)) := by
        simp only [HomologicalComplex₂.total_d, Preadditive.comp_add,
          HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Functor.map_add]
      _ = _ := by
        rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
          HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
          d₁_comparisonComponent F B i j q hij, d₂_comparisonComponent F B i j q hij]

@[reassoc (attr := simp)]
theorem ι_comparison (i j q : ℤ) (hij : i + j = q) :
    (mapped F B).ιTotal (.up ℤ) i j q hij ≫ (comparison F B).f q =
      F.map (B.ιTotal (.up ℤ) i j q hij) :=
  ι_comparisonComponent F B i j q hij

variable {B} {E : HomologicalComplex₂ C (.up ℤ) (.up ℤ)}
  [E.HasTotal (.up ℤ)] [(mapped F E).HasTotal (.up ℤ)]

theorem comparison_naturality (f : B ⟶ E) :
    HomologicalComplex₂.total.map ((mapBicomplex F).map f) (.up ℤ) ≫ comparison F E =
      comparison F B ≫ (F.mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex₂.total.map f (.up ℤ)) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply HomologicalComplex₂.total.hom_ext (K := mapped F B)
  intro i j hij
  simp only [HomologicalComplex.comp_f, Category.assoc,
    HomologicalComplex₂.ιTotal_map_assoc, ι_comparison, ι_comparison_assoc]
  change F.map ((f.f i).f j) ≫ F.map (E.ιTotal (.up ℤ) i j q hij) =
    F.map (B.ιTotal (.up ℤ) i j q hij) ≫ F.map ((HomologicalComplex₂.total.map f (.up ℤ)).f q)
  rw [← Functor.map_comp, ← Functor.map_comp, HomologicalComplex₂.ιTotal_map]

end WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor


