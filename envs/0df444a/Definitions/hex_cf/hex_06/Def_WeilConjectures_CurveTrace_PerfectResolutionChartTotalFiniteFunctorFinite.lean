-- Prove2me | Definitions.hex_cf.hex_06.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalFiniteFunctorFinite
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartTotalFiniteFunctorFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:41.004169+00:00
-- url     : https://prove2.me/theorems/cf0632f3-2599-5ff2-b1ab-39d016feeeb2
-- title:
--   Additive functors commute with totals of bounded-below double complexes
-- statement:
--   For a double complex vanishing for $i<a$ or $j<b$, each total degree is a finite biproduct, and the comparison from the total of $F(B)$ to $F$ of the total is an isomorphism for every additive $F$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Definitions.hex_c0.hex_2d.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiniteDiagonal
import Definitions.hex_d4.hex_33.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorChain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Additive functors commute with totals of bounded-below double complexes -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe v₁ v₂ u₁ u₂
namespace WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor
open CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  (F : C ⥤ D) [F.Additive]
  (B : HomologicalComplex₂ C (.up ℤ) (.up ℤ))
  [B.HasTotal (.up ℤ)] [((mapped F B)).HasTotal (.up ℤ)]
  (a b : ℤ) (hvanish : ∀ i j : ℤ, i < a ∨ j < b → IsZero ((B.X i).X j))

include hvanish

theorem mapped_vanish (i j : ℤ) (h : i < a ∨ j < b) :
    IsZero (((mapped F B).X i).X j) :=
  F.map_isZero (hvanish i j h)

@[reassoc]
theorem ι_finiteDiagonal_inv (q : ℤ) (d : ActiveDiagonal a b q) :
    biproduct.ι (activeDiagonalFamily B a b q) d ≫
        (totalFiniteDiagonalIso B a b q hvanish).inv =
      B.ιTotal (.up ℤ) d.val.1 d.val.2 q d.property.1 := by
  change biproduct.ι _ d ≫ biproduct.desc _ = _
  apply biproduct.ι_desc

theorem comparisonComponent_isIso (q : ℤ) : IsIso (comparisonComponent F B q) := by
  let eC := totalFiniteDiagonalIso B a b q hvanish
  let eD := totalFiniteDiagonalIso (mapped F B) a b q (mapped_vanish F B a b hvanish)
  let e : ((mapped F B).total (.up ℤ)).X q ≅ F.obj ((B.total (.up ℤ)).X q) :=
    eD ≪≫ (F.mapBiproduct (activeDiagonalFamily B a b q)).symm ≪≫ F.mapIso eC.symm
  have he : e.hom = comparisonComponent F B q := by
    rw [← cancel_epi eD.inv]
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Iso.inv_hom_id_assoc]
    apply biproduct.hom_ext'
    intro d
    simp only [Functor.mapBiproduct_inv, ← Category.assoc, biproduct.ι_desc]
    rw [← Functor.map_comp, ι_finiteDiagonal_inv B a b hvanish q d]
    rw [ι_finiteDiagonal_inv (mapped F B) a b (mapped_vanish F B a b hvanish) q d,
      ι_comparisonComponent]
  rw [← he]
  infer_instance

theorem comparison_isIso : IsIso (comparison F B) := by
  letI (q : ℤ) : IsIso ((comparison F B).f q) := comparisonComponent_isIso F B a b hvanish q
  exact HomologicalComplex.Hom.isIso_of_components (comparison F B)

end WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor


