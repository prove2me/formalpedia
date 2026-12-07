-- Prove2me | Definitions.hex_9d.hex_17.Def_WeilConjectures_CurveTrace_PerfectFiniteHomPullbackAugmentation
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomPullbackAugmentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:22.883159+00:00
-- url     : https://prove2.me/theorems/9d17796d-06f1-5e52-9555-3ef886d35cd5
-- title:
--   Pullback along an isomorphism of the resolution of a sheaf of equivariant homomorphisms is compatible with the augmentations
-- statement:
--   Let $G$ be a finite monoid acting additively on a finite abelian group $M$ through $\sigma$. For an abelian sheaf $A$ with $G$-action on the small étale site of a scheme, $\mathcal Hom_G(M,A)$ is the sheaf of additive equivariant maps, and applying $\mathcal Hom_G(M,-)$ to the normalized Godement resolution of $A$ gives the complex `FiniteHom.resolution σ A`, indexed by $\mathbb N$. Let $f\colon X\to Y$ be an isomorphism of schemes and $A$ a sheaf with $G$-action on $Y$.
--
--   - `FiniteHom.actionResolutionPullback_unit`: $f^*$ of the unit of $A$ into its Godement step, followed by the degree-$0$ component of the pullback map of equivariant Godement resolutions, is the unit of $f^*A$. This statement does not require $G$ to be finite.
--   - `FiniteHom.resolutionPullback_augmentationMap`: $f^*$ of the augmentation $\mathcal Hom_G(M,A)\to$ (degree $0$ of the resolution), followed by the degree-$0$ component of `resolutionPullback`, equals the comparison isomorphism $f^*\mathcal Hom_G(M,A)\cong\mathcal Hom_G(M,f^*A)$ followed by the augmentation for $f^*A$.
--   - `FiniteHom.resolutionPullback_augmentation`: the same compatibility as an equality of morphisms of $\mathbb N$-indexed complexes, from the complex with $f^*\mathcal Hom_G(M,A)$ in degree $0$ to the resolution of $f^*A$.
--
--   **Formalization Note.** Schemes, $G$, $M$ are in universe $0$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite G]` is not a hypothesis of `actionResolutionPullback_unit`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_56.hex_19.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolutionPullback
import Definitions.hex_ab.hex_2e.Def_WeilConjectures_CurveTrace_PerfectFiniteHomSequence
import Definitions.hex_12.hex_df.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeIterated
import Definitions.hex_69.hex_99.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeNaturality
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_ae.hex_a0.Def_WeilConjectures_CurveTrace_PerfectResolutionCriterion
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G)

omit [Finite G] in
theorem _root_.WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback_unit :
    ((FiniteFields.Etale.smallEtalePullback f).mapAction G).map (WeilConjectures.CurveTrace.FiniteHom.godementUnit A) ≫
        (WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback f A).f 0 =
      WeilConjectures.CurveTrace.FiniteHom.godementUnit (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) := by
  apply Action.hom_ext
  change (FiniteFields.Etale.smallEtalePullback f).map ((WeilConjectures.CurveTrace.Godement.unit Y).app A.V) ≫
      (WeilConjectures.CurveTrace.Godement.termBaseChange f 0).app A.V =
    (WeilConjectures.CurveTrace.Godement.unit X).app ((FiniteFields.Etale.smallEtalePullback f).obj A.V)
  exact WeilConjectures.CurveTrace.Godement.termBaseChange_zero_unit f A.V

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_augmentationMap :
    (FiniteFields.Etale.smallEtalePullback f).map (WeilConjectures.CurveTrace.FiniteHom.augmentationMap σ A) ≫ (WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A).f 0 =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom ≫
        WeilConjectures.CurveTrace.FiniteHom.augmentationMap σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) := by
  rw [WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_f]
  change (FiniteFields.Etale.smallEtalePullback f).map ((WeilConjectures.CurveTrace.FiniteHom.functor σ).map (WeilConjectures.CurveTrace.FiniteHom.godementUnit A)) ≫
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) (((WeilConjectures.CurveTrace.Godement.step Y).mapAction G).obj A)).hom ≫
        (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback f A).f 0) = _
  rw [← Category.assoc, WeilConjectures.CurveTrace.FiniteHom.comparison_naturality, Category.assoc, ← Functor.map_comp,
    WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback_unit]
  rfl

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_augmentation :
    (singleMapHomologicalComplex (FiniteFields.Etale.smallEtalePullback f) (ComplexShape.up ℕ) 0).inv.app
        ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
      ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A) ≫ WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A =
      (CochainComplex.single₀ (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).map
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom ≫
          WeilConjectures.CurveTrace.FiniteHom.augmentation σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) := by
  apply from_single_hom_ext
  simp only [comp_f, singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, WeilConjectures.CurveTrace.FiniteHom.augmentation, WeilConjectures.CurveTrace.ResolutionCriterion.augmentation_zero]
  change (𝟙 _ ≫ (FiniteFields.Etale.smallEtalePullback f).map (𝟙 _)) ≫
      (FiniteFields.Etale.smallEtalePullback f).map (WeilConjectures.CurveTrace.FiniteHom.augmentationMap σ A) ≫ (WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A).f 0 =
    (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom ≫
      WeilConjectures.CurveTrace.FiniteHom.augmentationMap σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  exact WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_augmentationMap f σ A

end WeilConjectures.CurveTrace.FiniteHom

end


