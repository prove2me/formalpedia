-- Prove2me | Definitions.hex_53.hex_17.Def_WeilConjectures_CurveTrace_InjectiveNativeFactors
-- name    : WeilConjectures_CurveTrace_InjectiveNativeFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T21:00:18.580866+00:00
-- url     : https://prove2.me/theorems/53172acf-1b22-4ec5-9c1a-32ebb8a74a05
-- title:
--   The derived-functor isomorphism of an injective resolution, read through the general resolution isomorphism
-- statement:
--   Let $\mathcal C,\mathcal D$ be abelian categories with derived categories, $\mathcal C$ with enough injectives, $A\to R^\bullet$ an injective resolution and $F$ an additive functor.
--
--   - $R^\bullet$ as a bounded-below complex, and the augmentation $A[0]\to R^\bullet$ as a map of bounded-below complexes; this augmentation is a quasi-isomorphism (registered as an instance).
--   - The isomorphism $R^+F(A[0])\cong F(R^\bullet)$ of `DerivedResolution` is, by definition, the isomorphism of `AcyclicComparisonNaturality` for the resolution $R^\bullet$, followed by the canonical identification of the two localization functors.
--
--   **Formalization Note.** The invertibility of the unit of $R^+F$ at $R^\bullet$, used in the statement, is a local instance, not exported.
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
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The derived-functor isomorphism of an injective resolution, read through the general resolution isomorphism -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (R : InjectiveResolution A) (F : C ⥤ D) [F.Additive]

/-- The complex of an injective resolution, as a bounded-below cochain complex. -/
abbrev injectivePlus : CochainComplex.Plus C := ⟨R.cochainComplex, 0, inferInstance⟩

/-- The augmentation of an injective resolution, as a map of bounded-below complexes from `A` in degree `0`. -/
def injectiveAugmentationPlus : singlePlus A ⟶ injectivePlus R := ObjectProperty.homMk R.ι'

/-- The augmentation of an injective resolution is a quasi-isomorphism. Registered as an instance. -/
instance injectiveAugmentationPlus_quasiIso : QuasiIso (injectiveAugmentationPlus R).hom := by
  change QuasiIso R.ι'
  infer_instance

local instance injectiveComparisonUnit :
    IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj (injectivePlus R))) := by
  haveI (i : ℤ) : Injective ((injectivePlus R).obj.X i) := by
    change Injective (R.cochainComplex.X i)
    infer_instance
  infer_instance

theorem resolutionIso_factor :
    resolutionIso R F = DerivedCategory.Plus.ι.mapIso
      (viaResolutionPlusIso (injectivePlus R) (injectiveAugmentationPlus R) F) ≪≫
        (DerivedCategory.quotientCompQhIso D).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex) := rfl

end WeilConjectures.CurveTrace.DerivedResolution


