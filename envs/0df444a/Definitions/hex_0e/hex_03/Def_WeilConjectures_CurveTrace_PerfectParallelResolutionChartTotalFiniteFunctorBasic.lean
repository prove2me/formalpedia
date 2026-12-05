-- Prove2me | Definitions.hex_0e.hex_03.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorBasic
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:06.515681+00:00
-- url     : https://prove2.me/theorems/0e0379fd-2d68-589f-9b6b-8d213eccd68b
-- title:
--   Comparing a functor applied termwise to a bicomplex with the functor applied to its total complex
-- statement:
--   Let $F$ be an additive functor and $B$ a bicomplex indexed by $\mathbb Z\times\mathbb Z$. `mapBicomplex F` applies $F$ termwise (`mapped F B`); `comparisonComponent F B q`: $\mathrm{Tot}(F(B))^q\to F(\mathrm{Tot}(B)^q)$ is induced by $F$ applied to the inclusions, and is compatible with inclusions and with both differentials. No hypothesis on the support or on preservation of coproducts is made.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparing a functor applied termwise to a bicomplex with the functor applied to its total complex -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe v₁ v₂ u₁ u₂
namespace WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- The functor applying `F` termwise to bicomplexes. -/
abbrev mapBicomplex :=
  (F.mapHomologicalComplex (.up ℤ)).mapHomologicalComplex (.up ℤ)

/-- The bicomplex `F(B)`. -/
abbrev mapped (B : HomologicalComplex₂ C (.up ℤ) (.up ℤ)) :
    HomologicalComplex₂ D (.up ℤ) (.up ℤ) := (mapBicomplex F).obj B

variable (B : HomologicalComplex₂ C (.up ℤ) (.up ℤ))
  [B.HasTotal (.up ℤ)] [(mapped F B).HasTotal (.up ℤ)]

/-- The comparison `Tot(F(B))^q ⟶ F(Tot(B)^q)`. -/
def comparisonComponent (q : ℤ) :
    ((mapped F B).total (.up ℤ)).X q ⟶ F.obj ((B.total (.up ℤ)).X q) :=
  (mapped F B).totalDesc (fun i j hij => F.map (B.ιTotal (.up ℤ) i j q hij))

@[reassoc (attr := simp)]
theorem ι_comparisonComponent (i j q : ℤ) (hij : i + j = q) :
    (mapped F B).ιTotal (.up ℤ) i j q hij ≫ comparisonComponent F B q =
      F.map (B.ιTotal (.up ℤ) i j q hij) := by
  apply HomologicalComplex₂.ι_totalDesc

theorem d₁_comparisonComponent (i j q : ℤ) (hij : i + j = q) :
    (mapped F B).d₁ (.up ℤ) i j (q + 1) ≫ comparisonComponent F B (q + 1) =
      F.map (B.d₁ (.up ℤ) i j (q + 1)) := by
  have h : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have he : i + 1 + j = q + 1 := by omega
  rw [HomologicalComplex₂.d₁_eq _ _ h _ _ he,
    HomologicalComplex₂.d₁_eq B _ h _ _ he]
  simp [Functor.map_comp]

theorem d₂_comparisonComponent (i j q : ℤ) (hij : i + j = q) :
    (mapped F B).d₂ (.up ℤ) i j (q + 1) ≫ comparisonComponent F B (q + 1) =
      F.map (B.d₂ (.up ℤ) i j (q + 1)) := by
  have h : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
  have he : i + (j + 1) = q + 1 := by omega
  rw [HomologicalComplex₂.d₂_eq _ _ _ h _ he,
    HomologicalComplex₂.d₂_eq B _ _ h _ he]
  simp [Linear.units_smul_comp, Category.assoc, ι_comparisonComponent,
    Functor.map_units_smul, Functor.map_comp]
  rfl

end WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor


