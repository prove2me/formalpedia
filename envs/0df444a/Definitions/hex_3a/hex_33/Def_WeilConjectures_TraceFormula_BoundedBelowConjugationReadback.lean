-- Prove2me | Definitions.hex_3a.hex_33.Def_WeilConjectures_TraceFormula_BoundedBelowConjugationReadback
-- name    : WeilConjectures_TraceFormula_BoundedBelowConjugationReadback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:29.071608+00:00
-- url     : https://prove2.me/theorems/3a33c3a3-fe63-5919-bcec-c9c1de7ff40f
-- title:
--   Conjugation by an endofunctor on the bounded below derived category
-- statement:
--   For an additive endofunctor $G$ of an abelian category with derived category, conjugation of a morphism of the bounded below derived category by $G$ is read back through the fully faithful inclusion into the full derived category (`plus_conjugation_readback`).
-- source:
--   Auxiliary material of this formalization (derived categories), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Conjugation by an endofunctor on the bounded below derived category -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.CoefficientComplex
namespace WeilConjectures.TraceFormula.Glue.Native
set_option Elab.async false
set_option maxHeartbeats 400000

theorem plus_conjugation_readback
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (G : C ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (A B : DerivedCategory.Plus C)
    (e : DerivedCategory.Plus.ι.obj A ≅ DerivedCategory.Plus.ι.obj B)
    (b : (exactDerivedPlusFunctor G).obj A ⟶ A)
    (r : (exactDerivedPlusFunctor G).obj B ⟶ B)
    (bD : G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj A) ⟶
      DerivedCategory.Plus.ι.obj A)
    (rD : G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj B) ⟶
      DerivedCategory.Plus.ι.obj B)
    (hb : DerivedCategory.Plus.ι.map b = bD)
    (hr : DerivedCategory.Plus.ι.map r = rD)
    (h : G.mapDerivedCategory.map e.inv ≫ bD ≫ e.hom = rD) :
    DerivedCategory.Plus.ι.map
        ((exactDerivedPlusFunctor G).map (DerivedCategory.Plus.ι.preimageIso e).inv ≫
          b ≫ (DerivedCategory.Plus.ι.preimageIso e).hom) =
      DerivedCategory.Plus.ι.map r := by
  have hi : DerivedCategory.Plus.ι.map
      ((exactDerivedPlusFunctor G).map (DerivedCategory.Plus.ι.preimageIso e).inv) =
      G.mapDerivedCategory.map e.inv :=
    congrArg G.mapDerivedCategory.map (DerivedCategory.Plus.ι.map_preimage e.inv)
  have he : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.ι.preimageIso e).hom = e.hom :=
    DerivedCategory.Plus.ι.map_preimage _
  simp only [CategoryTheory.Functor.map_comp]
  rw [hi, hb, he, hr]
  exact h

end WeilConjectures.TraceFormula.Glue.Native


