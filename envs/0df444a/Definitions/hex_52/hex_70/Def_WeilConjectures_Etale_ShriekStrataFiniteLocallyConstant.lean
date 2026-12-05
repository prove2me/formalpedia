-- Prove2me | Definitions.hex_52.hex_70.Def_WeilConjectures_Etale_ShriekStrataFiniteLocallyConstant
-- name    : WeilConjectures_Etale_ShriekStrataFiniteLocallyConstant
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:50:49.195968+00:00
-- url     : https://prove2.me/theorems/52707ebe-9132-5997-9ae3-90acb463656b
-- title:
--   Extension by zero along an étale map and finite local constancy on the strata of a base change
-- statement:
--   Let $j:U\to X$ be étale. `ShriekPreservesFLC j` means that $j_!$ sends finite locally constant sheaves to finite locally constant sheaves.
--
--   For a morphism $e:Z\to X$ such that the base change $U\times_XZ\to Z$ of $j$ has this property, and $G$ finite locally constant on $U$, the sheaf $e^*j_!G$ is finite locally constant (by the base change isomorphism $e^*j_!\cong j'_!g^*$).
-- source:
--   Auxiliary statement of this formalization (standard étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an étale map and finite local constancy on the strata of a base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- `j_!` sends finite locally constant sheaves to finite locally constant sheaves. -/
def ShriekPreservesFLC {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] : Prop :=
  ∀ G : SmallEtaleAbelianSheaf U, IsFiniteLocallyConstant G →
    IsFiniteLocallyConstant ((shriek j).obj G)

theorem isFiniteLocallyConstant_pullback_shriek {U X Z : Scheme.{u}} (j : U ⟶ X) [Etale j]
    (e : Z ⟶ X) (he : ShriekPreservesFLC (pullback.snd j e))
    {G : SmallEtaleAbelianSheaf U} (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant ((smallEtalePullback e).obj ((shriek j).obj G)) :=
  (isFiniteLocallyConstant_iso ((shriekBaseChangeIso j e).app G)).mpr
    (he _ (isFiniteLocallyConstant_pullback _ hG))

end WeilConjectures.Etale


