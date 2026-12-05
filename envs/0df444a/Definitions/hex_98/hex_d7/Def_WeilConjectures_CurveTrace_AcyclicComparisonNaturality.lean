-- Prove2me | Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
-- name    : WeilConjectures_CurveTrace_AcyclicComparisonNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:00:35.152078+00:00
-- url     : https://prove2.me/theorems/98d73ce8-6649-4028-8cc2-8a5d3b1e50c5
-- title:
--   The right derived functor at an object, computed by a resolution on which the unit is invertible
-- statement:
--   Let $\mathcal C,\mathcal D$ be abelian categories with derived categories, $\mathcal C$ with enough injectives, $A$ an object, $K$ a bounded-below complex and $s:A[0]\to K$ a quasi-isomorphism.
--
--   - The isomorphism $A[0]\cong K$ in $D^+(\mathcal C)$ given by $s$.
--   - For an additive functor $F$ whose unit is invertible at $K$ (i.e. $K$ computes $R^+F$), the isomorphism $R^+F(A[0])\cong F(K)$ in $D^+(\mathcal D)$.
--
--   Invertibility of the unit at $K$ is a hypothesis (an instance argument). The file also declares section variables for a second functor and a natural transformation that no declaration uses; they carry no statement.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 16.7 (Leray's acyclicity lemma, tag 015E), p. 59, for the situation in which the unit is invertible. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The right derived functor at an object, computed by a resolution on which the unit is invertible -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (K : CochainComplex.Plus C) (s : singlePlus A ⟶ K) [QuasiIso s.hom]

/-- The isomorphism in the bounded-below derived category between `A[0]` and a complex `K`, given by a quasi-isomorphism `s : A[0] ⟶ K`. -/
def resolutionDerivedIso : DerivedCategory.Plus.Q.obj (singlePlus A) ≅ DerivedCategory.Plus.Q.obj K := by
  let a := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map s)
  haveI : IsIso a :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso C) _
      (HomotopyCategory.Plus.quotient_map_mem_quasiIso s)
  exact asIso a

variable (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]

/-- If the unit of the right derived functor of `F` is invertible at `K`, the isomorphism between `R⁺F(A[0])` and the image of `F K`. -/
def viaResolutionPlusIso :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (singlePlus A)) ≅
      DerivedCategory.Plus.Qh.obj
        (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient C).obj K)) :=
  F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso K s) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))).symm

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
  [IsIso (G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]

end WeilConjectures.CurveTrace.DerivedResolution


