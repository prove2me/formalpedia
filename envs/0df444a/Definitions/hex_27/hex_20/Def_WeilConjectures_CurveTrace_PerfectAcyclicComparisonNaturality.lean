-- Prove2me | Definitions.hex_27.hex_20.Def_WeilConjectures_CurveTrace_PerfectAcyclicComparisonNaturality
-- name    : WeilConjectures_CurveTrace_PerfectAcyclicComparisonNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:24.501365+00:00
-- url     : https://prove2.me/theorems/27204b9b-03a4-566a-8e2c-f3a89a176d3f
-- title:
--   Naturality in the functor of the comparison between a right derived functor and its value on an acyclic resolution
-- statement:
--   Let $\mathcal C$, $\mathcal D$ be abelian categories, $\mathcal C$ with enough injectives. Let $A$ be an object of $\mathcal C$, $K$ a bounded-below complex in $\mathcal C$ and $s\colon A[0]\to K$ a quasi-isomorphism. For an additive functor $F\colon\mathcal C\to\mathcal D$ such that the unit of the right derived functor $R^+F$ is invertible at $K$, the bundle on acyclic comparison provides an isomorphism `viaResolutionPlusIso K s F` $\colon R^+F(A[0])\cong F(K)$ in $D^+(\mathcal D)$.
--
--   The file proves one statement.
--
--   - `viaResolutionPlusIso_naturality`: let $\alpha\colon F\to G$ be a natural transformation of additive functors, both with invertible unit at $K$. Then the square formed by $R^+\alpha$ at $A[0]$, the two comparison isomorphisms, and the image in $D^+(\mathcal D)$ of $\alpha_K\colon F(K)\to G(K)$ commutes.
--
--   **Formalization Note.** Derived categories are those of Mathlib (`DerivedCategory.Plus`), given through `HasDerivedCategory` instances. $R^+\alpha$ is `rightDerivedPlusMap α` and $\alpha_K$ is `mapHomotopyPlus α` applied to the image of $K$ in the homotopy category. The hypothesis on the unit is an `IsIso` instance argument.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (K : CochainComplex.Plus C) (s : WeilConjectures.CurveTrace.DerivedResolution.singlePlus A ⟶ K) [QuasiIso s.hom]

variable (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
  [IsIso (G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]

theorem _root_.WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_naturality :
    (WeilConjectures.CurveTrace.DerivedResolution.rightDerivedPlusMap α).app (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus A)) ≫
        (WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso K s G).hom =
      (WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso K s F).hom ≫ DerivedCategory.Plus.Qh.map
        ((WeilConjectures.CurveTrace.DerivedResolution.mapHomotopyPlus α).app ((HomotopyCategory.Plus.quotient C).obj K)) := by
  let H := (HomotopyCategory.Plus.quotient C).obj K
  let uF := F.rightDerivedFunctorPlusUnit.app H
  let uG := G.rightDerivedFunctorPlusUnit.app H
  haveI : IsIso uF := by dsimp [uF, H]; infer_instance
  haveI : IsIso uG := by dsimp [uG, H]; infer_instance
  apply (cancel_mono uG).1
  change ((WeilConjectures.CurveTrace.DerivedResolution.rightDerivedPlusMap α).app _ ≫
      G.rightDerivedFunctorPlus.map (WeilConjectures.CurveTrace.DerivedResolution.resolutionDerivedIso K s).hom ≫ inv uG) ≫ uG =
    ((F.rightDerivedFunctorPlus.map (WeilConjectures.CurveTrace.DerivedResolution.resolutionDerivedIso K s).hom ≫ inv uF) ≫
      DerivedCategory.Plus.Qh.map ((WeilConjectures.CurveTrace.DerivedResolution.mapHomotopyPlus α).app H)) ≫ uG
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [show DerivedCategory.Plus.Qh.map ((WeilConjectures.CurveTrace.DerivedResolution.mapHomotopyPlus α).app H) ≫ uG =
      uF ≫ (WeilConjectures.CurveTrace.DerivedResolution.rightDerivedPlusMap α).app (DerivedCategory.Plus.Qh.obj H) from
        (WeilConjectures.CurveTrace.DerivedResolution.rightDerivedPlusMap_fac α H).symm]
  simp only [IsIso.inv_hom_id_assoc]
  exact ((WeilConjectures.CurveTrace.DerivedResolution.rightDerivedPlusMap α).naturality (WeilConjectures.CurveTrace.DerivedResolution.resolutionDerivedIso K s).hom).symm

end WeilConjectures.CurveTrace.DerivedResolution

end


