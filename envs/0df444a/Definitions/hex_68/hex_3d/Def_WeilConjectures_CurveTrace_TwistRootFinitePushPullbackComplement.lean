-- Prove2me | Definitions.hex_68.hex_3d.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement
-- name    : WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:21:45.046256+00:00
-- url     : https://prove2.me/theorems/683da1a5-be1c-5964-b0b8-9dfe95c84359
-- title:
--   The isomorphisms computing derived global sections on two resolutions are compatible with a map of resolutions under the augmentations
-- statement:
--   Let $Z$ be a scheme, $A$ an abelian sheaf on its small étale site, and $s\colon A[0]\to K$, $t\colon A[0]\to L$ quasi-isomorphisms to bounded-below complexes at which the unit of the right derived functor of global sections is invertible. Then `viaQ K s` and `viaQ L t` are isomorphisms, in the derived category of abelian groups, between $R\Gamma(Z,A)$ and $\Gamma(Z,K)$, resp. $\Gamma(Z,L)$.
--
--   The file proves one statement.
--
--   - `Godement.viaQ_strict`: for a morphism of complexes $\varphi\colon K\to L$ with $s\,;\varphi=t$, the isomorphism `viaQ K s` followed by the class of $\Gamma(\varphi)$ is the isomorphism `viaQ L t`.
--
--   **Formalization Note.** Schemes are in universe $0$. In the published file the proof cites the lemmas `viaQ_strict_unit`, `viaQ_strict_resolution` and `viaQ_strict_iota`, which are intermediate steps of the proof in the project's source; the statement is unchanged.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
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
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom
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
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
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
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_eb.hex_59.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackViaQIota
import Definitions.hex_bc.hex_95.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackViaQUnit
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

set_option Elab.async false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

namespace WeilConjectures.CurveTrace.Godement

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb


theorem _root_.WeilConjectures.CurveTrace.Godement.viaQ_strict {Z : Scheme.{0}} {A : FiniteFields.Etale.SmallEtaleAbelianSheaf Z}
    (K L : CochainComplex.Plus (FiniteFields.Etale.SmallEtaleAbelianSheaf Z))
    (s : WeilConjectures.CurveTrace.DerivedResolution.singlePlus A ⟶ K) [QuasiIso s.hom]
    (t : WeilConjectures.CurveTrace.DerivedResolution.singlePlus A ⟶ L) [QuasiIso t.hom]
    [IsIso ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf Z)).obj K))]
    [IsIso ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf Z)).obj L))]
    (φ : K.obj ⟶ L.obj) (h : s.hom ≫ φ = t.hom) :
    (WeilConjectures.CurveTrace.Godement.viaQ K s).hom ≫ DerivedCategory.Q.map
      (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) =
    (WeilConjectures.CurveTrace.Godement.viaQ L t).hom := by
  let S := WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)
  let q := HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  let φ' : K ⟶ L := ObjectProperty.homMk φ
  have hst : s ≫ φ' = t := ObjectProperty.hom_ext _ h
  have hd : (WeilConjectures.CurveTrace.DerivedResolution.resolutionDerivedIso K s).hom ≫ DerivedCategory.Plus.Qh.map (q.map φ') =
      (WeilConjectures.CurveTrace.DerivedResolution.resolutionDerivedIso L t).hom := WeilConjectures.CurveTrace.Godement.viaQ_strict_resolution K L s t φ' hst
  have hι := WeilConjectures.CurveTrace.Godement.viaQ_strict_iota K L φ
  simp only [WeilConjectures.CurveTrace.Godement.viaQ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso,
    Iso.symm_hom, asIso_inv, Category.assoc]
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality]
  rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% hι, ← hd]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

end WeilConjectures.CurveTrace.Godement

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

end WeilConjectures.CurveTrace.ParallelComponents.Comparison

end


