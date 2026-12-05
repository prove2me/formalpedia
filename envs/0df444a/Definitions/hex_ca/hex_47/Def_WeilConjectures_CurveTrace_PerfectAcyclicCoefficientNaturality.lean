-- Prove2me | Definitions.hex_ca.hex_47.Def_WeilConjectures_CurveTrace_PerfectAcyclicCoefficientNaturality
-- name    : WeilConjectures_CurveTrace_PerfectAcyclicCoefficientNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:44.597794+00:00
-- url     : https://prove2.me/theorems/ca47a53f-aeca-5577-9a66-9c85fba02c3b
-- title:
--   Naturality in the coefficient of the comparison between a right derived functor and a resolution
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between abelian categories with derived categories, $\mathcal C$ having enough injectives. For bounded-below resolutions $K$ of $A$ and $L$ of $B$ (given as maps from $A$ and $B$ placed in degree $0$) on which the unit of $R^+F$ is invertible, and a map of resolutions $\varphi:K\to L$ over a map $a$ of coefficients, the comparison isomorphisms of `resolutionDerivedIso` and `viaResolutionPlusIso` (identifying $A$ with $K$ and $R^+F(A)$ with $F(K)$ in the derived category) form commutative squares with $a$, $R^+F(a)$ and $F(\varphi)$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality in the coefficient of the comparison between a right derived functor and a resolution -/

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

include hφ in
theorem resolutionDerivedIso_coefficient_square :
    (resolutionDerivedIso K s).hom ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ) =
        DerivedCategory.Plus.Q.map a ≫ (resolutionDerivedIso L t).hom := by
  change DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map s) ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ) =
    DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map a) ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map t)
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hφ]

variable (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]

include hφ in
theorem viaResolutionPlusIso_coefficient_square :
    (viaResolutionPlusIso K s F).hom ≫ DerivedCategory.Plus.Qh.map
        (F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map φ)) =
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫
        (viaResolutionPlusIso L t F).hom := by
  let HK := (HomotopyCategory.Plus.quotient C).obj K
  let HL := (HomotopyCategory.Plus.quotient C).obj L
  let b := (HomotopyCategory.Plus.quotient C).map φ
  let uK := F.rightDerivedFunctorPlusUnit.app HK
  let uL := F.rightDerivedFunctorPlusUnit.app HL
  haveI : IsIso uK := by dsimp [uK, HK]; infer_instance
  haveI : IsIso uL := by dsimp [uL, HL]; infer_instance
  apply (cancel_mono uL).1
  change ((F.rightDerivedFunctorPlus.map (resolutionDerivedIso K s).hom ≫ inv uK) ≫
      DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map b)) ≫ uL =
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫
      F.rightDerivedFunctorPlus.map (resolutionDerivedIso L t).hom ≫ inv uL) ≫ uL
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [show DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map b) ≫ uL =
      uK ≫ F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map b) from
        F.rightDerivedFunctorPlusUnit.naturality b]
  rw [IsIso.inv_hom_id_assoc, ← Functor.map_comp,
    resolutionDerivedIso_coefficient_square K L s t a φ hφ, Functor.map_comp]

end WeilConjectures.CurveTrace.DerivedResolution


