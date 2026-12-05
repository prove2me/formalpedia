-- Prove2me | Definitions.hex_89.hex_38.Def_WeilConjectures_CurveTrace_DerivedNaturalIso
-- name    : WeilConjectures_CurveTrace_DerivedNaturalIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:00:36.16623+00:00
-- url     : https://prove2.me/theorems/8938452b-110e-4aa9-8c5d-9162845e8ad1
-- title:
--   A natural isomorphism of additive functors induces isomorphisms of right derived functors
-- statement:
--   In the setting of the induced transformations of right derived functors (abelian categories with derived categories, the source having enough injectives), let $\alpha:F\to G$ be a natural isomorphism of additive functors.
--
--   - The induced transformation on bounded-below homotopy categories and the induced transformation $R^+F\to R^+G$ are isomorphisms (both registered as instances).
--   - If the unit of $R^+F$ is an isomorphism at an object $K$ of $K^+$, so is the unit of $R^+G$ at $K$: a complex computing $R^+F$ also computes $R^+G$.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A natural isomorphism of additive functors induces isomorphisms of right derived functors -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) [IsIso α]

/-- For a natural isomorphism `α`, the induced transformation on bounded-below homotopy categories is an isomorphism. Registered as an instance. -/
instance mapHomotopyPlus_isIso : IsIso (mapHomotopyPlus α) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro K
  haveI : IsIso ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K.obj.as) :=
    ((NatIso.mapHomologicalComplex (asIso α) (ComplexShape.up ℤ)).app K.obj.as).isIso_hom
  haveI : IsIso ((mapHomotopyPlus α).app K).hom := by
    change IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K.obj.as))
    infer_instance
  exact (ObjectProperty.isIso_hom_iff _).1 inferInstance

/-- For a natural isomorphism `α`, the induced transformation of right derived functors is an isomorphism. Registered as an instance. -/
instance rightDerivedPlusMap_isIso : IsIso (rightDerivedPlusMap α) :=
  (Functor.rightDerivedNatIso F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C)
    (asIso (Functor.whiskerRight (mapHomotopyPlus α) DerivedCategory.Plus.Qh))).isIso_hom

include α in
theorem rightDerivedPlusUnit_isIso_of_natIso (K : HomotopyCategory.Plus C)
    [IsIso (F.rightDerivedFunctorPlusUnit.app K)] :
    IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
  haveI : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedPlusMap α).app (DerivedCategory.Plus.Qh.obj K)) := inferInstance
  haveI : IsIso (DerivedCategory.Plus.Qh.map ((mapHomotopyPlus α).app K) ≫
      G.rightDerivedFunctorPlusUnit.app K) := by
    rw [← rightDerivedPlusMap_fac α K]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (DerivedCategory.Plus.Qh.map ((mapHomotopyPlus α).app K))
    (G.rightDerivedFunctorPlusUnit.app K)

end WeilConjectures.CurveTrace.DerivedResolution


