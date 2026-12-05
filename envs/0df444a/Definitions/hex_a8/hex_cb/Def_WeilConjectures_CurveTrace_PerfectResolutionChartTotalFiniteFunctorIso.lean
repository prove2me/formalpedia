-- Prove2me | Definitions.hex_a8.hex_cb.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalFiniteFunctorIso
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalFiniteFunctorIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:32.428173+00:00
-- url     : https://prove2.me/theorems/a8cb98ca-726d-5021-9270-9ce3c0951040
-- title:
--   The isomorphism between $F$ of a total and the total of $F$
-- statement:
--   `totalFunctorIso F B a b hvanish`: $F(\operatorname{Tot}B)\cong\operatorname{Tot}F(B)$ for $B$ bounded below in both directions and $F$ additive, compatible with the summand inclusions and natural in $B$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Definitions.hex_cf.hex_06.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalFiniteFunctorFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The isomorphism between $F$ of a total and the total of $F$ -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe v₁ v₂ u₁ u₂
namespace WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  (F : C ⥤ D) [F.Additive]
  (B : HomologicalComplex₂ C (.up ℤ) (.up ℤ))
  [B.HasTotal (.up ℤ)] [(mapped F B).HasTotal (.up ℤ)]
  (a b : ℤ) (hvanish : ∀ i j : ℤ, i < a ∨ j < b → IsZero ((B.X i).X j))

/-- An additive functor commutes with the total of a bounded-below double complex. -/
def totalFunctorIso : (F.mapHomologicalComplex (.up ℤ)).obj (B.total (.up ℤ)) ≅
    (mapped F B).total (.up ℤ) := by
  letI := comparison_isIso F B a b hvanish
  exact (asIso (comparison F B)).symm

@[simp]
theorem totalFunctorIso_inv : (totalFunctorIso F B a b hvanish).inv = comparison F B := rfl

@[reassoc (attr := simp)]
theorem ι_totalFunctorIso_inv (i j q : ℤ) (hij : i + j = q) :
    (mapped F B).ιTotal (.up ℤ) i j q hij ≫ (totalFunctorIso F B a b hvanish).inv.f q =
      F.map (B.ιTotal (.up ℤ) i j q hij) :=
  ι_comparison F B i j q hij

@[reassoc (attr := simp)]
theorem map_ι_totalFunctorIso_hom (i j q : ℤ) (hij : i + j = q) :
    F.map (B.ιTotal (.up ℤ) i j q hij) ≫ (totalFunctorIso F B a b hvanish).hom.f q =
      (mapped F B).ιTotal (.up ℤ) i j q hij := by
  rw [← ι_totalFunctorIso_inv F B a b hvanish i j q hij, Category.assoc,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]

variable {B} {E : HomologicalComplex₂ C (.up ℤ) (.up ℤ)}
  [E.HasTotal (.up ℤ)] [(mapped F E).HasTotal (.up ℤ)]

theorem totalFunctorIso_naturality (f : B ⟶ E) (a' b' : ℤ)
    (hE : ∀ i j : ℤ, i < a' ∨ j < b' → IsZero ((E.X i).X j)) :
    (F.mapHomologicalComplex (.up ℤ)).map (HomologicalComplex₂.total.map f (.up ℤ)) ≫
        (totalFunctorIso F E a' b' hE).hom =
      (totalFunctorIso F B a b hvanish).hom ≫
        HomologicalComplex₂.total.map ((mapBicomplex F).map f) (.up ℤ) := by
  rw [← cancel_epi (totalFunctorIso F B a b hvanish).inv]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [totalFunctorIso_inv, ← comparison_naturality, Category.assoc,
    ← totalFunctorIso_inv F E a' b' hE, Iso.inv_hom_id, Category.comp_id]

end WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor


