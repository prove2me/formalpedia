-- Prove2me | Definitions.hex_61.hex_79.Def_WeilConjectures_CurveTrace_PerfectAcyclicStrictCoefficient
-- name    : WeilConjectures_CurveTrace_PerfectAcyclicStrictCoefficient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:29.591315+00:00
-- url     : https://prove2.me/theorems/617990ff-83f8-5bcb-8c8f-08b6cba7bd5c
-- title:
--   Naturality in the coefficient complex of the comparison through acyclic resolutions
-- statement:
--   The comparison isomorphism between the right derived functor $RF$ on bounded below complexes and $F$ applied to an $F$-acyclic resolution (`viaResolutionPlusIso`) is natural with respect to a map of complexes of integer coefficients (`viaResolutionPlusIso_coefficient_strict`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_ef.hex_3e.Def_WeilConjectures_CurveTrace_DerivedStrictSquare
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_ca.hex_47.Def_WeilConjectures_CurveTrace_PerfectAcyclicCoefficientNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality in the coefficient complex of the comparison through acyclic resolutions -/

noncomputable section
open CategoryTheory
namespace WeilConjectures.CurveTrace.DerivedResolution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A B : C} (K L : CochainComplex.Plus C)
  (s : singlePlus A ⟶ K) (t : singlePlus B ⟶ L) [QuasiIso s.hom] [QuasiIso t.hom]
  (a : singlePlus A ⟶ singlePlus B) (φ : K ⟶ L) (hφ : s ≫ φ = a ≫ t)
  (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]
include hφ in
theorem viaResolutionPlusIso_coefficient_strict :
    DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a)) ≫
      (DerivedCategory.Plus.ι.mapIso (viaResolutionPlusIso L t F) ≪≫
        (DerivedCategory.quotientCompQhIso D).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)).hom =
    (DerivedCategory.Plus.ι.mapIso (viaResolutionPlusIso K s F) ≪≫
        (DerivedCategory.quotientCompQhIso D).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj)).hom ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom) := by
  have hc := viaResolutionPlusIso_coefficient_square K L s t a φ hφ F
  have hf := functorHomotopyPlusIso_map F φ
  simp only [functorHomotopyPlusIso_hom, Category.comp_id, Category.id_comp] at hf
  rw [hf] at hc
  have hd := derived_strict_square (C := D)
    (K := F.mapCochainComplexPlus.obj K) (L := F.mapCochainComplexPlus.obj L)
    (viaResolutionPlusIso K s F) (viaResolutionPlusIso L t F)
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a))
    (F.mapCochainComplexPlus.map φ) hc.symm
  simpa only [Functor.mapCochainComplexPlus, ObjectProperty.lift, CochainComplex.Plus.ι,
    Functor.comp_obj, Functor.comp_map, ObjectProperty.ι_obj, ObjectProperty.ι_map,
    ObjectProperty.homMk_hom] using hd
end WeilConjectures.CurveTrace.DerivedResolution


