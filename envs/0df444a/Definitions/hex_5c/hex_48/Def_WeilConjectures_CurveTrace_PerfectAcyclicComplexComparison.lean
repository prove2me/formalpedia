-- Prove2me | Definitions.hex_5c.hex_48.Def_WeilConjectures_CurveTrace_PerfectAcyclicComplexComparison
-- name    : WeilConjectures_CurveTrace_PerfectAcyclicComplexComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:49.754974+00:00
-- url     : https://prove2.me/theorems/5c48d4a7-932a-5ccc-b05c-d66093ba51c3
-- title:
--   A right derived functor on a complex of acyclic objects, and its naturality
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between abelian categories with derived categories, $\mathcal C$ having enough injectives, and $K$ a bounded-below complex on which the unit of the right derived functor $R^+F$ is an isomorphism (for instance a complex of $F$-acyclic objects). `acyclicComplexIso F K` is the resulting isomorphism $R^+F(K)\cong F(K)$ in $D^+(\mathcal D)$; it is natural in maps $K\to L$ between such complexes.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A right derived functor on a complex of acyclic objects, and its naturality -/

noncomputable section
set_option autoImplicit false
open CategoryTheory
namespace WeilConjectures.CurveTrace.DerivedResolution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]
  (K : CochainComplex.Plus C)
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]

/-- The isomorphism `R⁺F(K) ≅ F(K)` in `D⁺(𝒟)` for a bounded-below complex `K` on which the unit of `R⁺F` is invertible. -/
def acyclicComplexIso :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K) :=
  (asIso (F.rightDerivedFunctorPlusUnit.app
    ((HomotopyCategory.Plus.quotient C).obj K))).symm ≪≫
      DerivedCategory.Plus.Qh.mapIso (functorHomotopyPlusIso F K)

variable {K} {L : CochainComplex.Plus C} (a : K ⟶ L)
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]

theorem acyclicComplexIso_naturality :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫
        (acyclicComplexIso F L).hom =
      (acyclicComplexIso F K).hom ≫ DerivedCategory.Plus.Q.map
        (F.mapCochainComplexPlus.map a) := by
  let H := HomotopyCategory.Plus.quotient C
  let uK := F.rightDerivedFunctorPlusUnit.app (H.obj K)
  let uL := F.rightDerivedFunctorPlusUnit.app (H.obj L)
  have hn : F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫ inv uL =
      inv uK ≫ DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map (H.map a)) := by
    apply (cancel_mono uL).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h := F.rightDerivedFunctorPlusUnit.naturality (H.map a)
    change DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map (H.map a)) ≫ uL =
      uK ≫ F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) at h
    rw [h, IsIso.inv_hom_id_assoc]
  change F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫ inv uL ≫
    DerivedCategory.Plus.Qh.map (functorHomotopyPlusIso F L).hom =
    (inv uK ≫ DerivedCategory.Plus.Qh.map (functorHomotopyPlusIso F K).hom) ≫ _
  rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp,
    functorHomotopyPlusIso_map, Functor.map_comp, ← Category.assoc]
  rfl

end WeilConjectures.CurveTrace.DerivedResolution


