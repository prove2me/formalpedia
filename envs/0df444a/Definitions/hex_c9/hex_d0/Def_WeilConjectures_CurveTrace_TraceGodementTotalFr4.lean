-- Prove2me | Definitions.hex_c9.hex_d0.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr4
-- name    : WeilConjectures_CurveTrace_TraceGodementTotalFr4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:21:23.14069+00:00
-- url     : https://prove2.me/theorems/c9d000e7-8c69-5f82-be7a-26a49a9f7a3d
-- title:
--   Naturality in the complex of the endomorphisms of total complexes of Godement sections induced by a map from the pullback along an automorphism
-- statement:
--   Let $Y$ be a scheme with an automorphism $\sigma$. For a complex $K$ of abelian sheaves on the small étale site of $Y$ with a morphism $\beta_K\colon\sigma^*K\to K$, the bundle on these endomorphisms defines endomorphisms of the double complex of Godement sections (`totalFrSecBicomplex`), of its abelian total complex (`totalFrAb`), and, for $K$ killed by $n$, of its total complex of $\mathbb Z/n$-modules (`totalFrLam`). Let $u\colon K\to L$ be a morphism of complexes with $\sigma^*u\,;\beta_L=\beta_K\,;u$.
--
--   - `totalFr_secIso_inv_naturality`, `totalFr_secIso_hom_naturality`: the identification `totalFrSecIso` between the two descriptions of the double complex of sections is natural in the complex.
--   - `totalFrBic_naturality`, `totalFrSec_naturality`: the map induced by $u$ on double complexes of sections commutes with the endomorphisms, in the two descriptions.
--   - `totalFrAb_naturality`: the map induced by $u$ on abelian total complexes commutes with `totalFrAb`.
--   - `totalFrLam_naturality`: for complexes killed by $n$, the map induced by $u$ on total complexes of $\mathbb Z/n$-modules commutes with `totalFrLam`.
--
--   All declarations are in the namespace `Trace`.
--
--   **Formalization Note.** Schemes are in universe $0$. Two functors are locally irreducible. Variables for a finite field and an open immersion are declared but not used.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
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
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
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
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_0e.hex_03.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorBasic
import Definitions.hex_c6.hex_40.Def_WeilConjectures_CurveTrace_PerfectZModComplexMapLift
import Definitions.hex_fe.hex_f0.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr1
import Definitions.hex_27.hex_01.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr2
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

section TotalFrSheaf

variable {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

attribute [local irreducible] WeilConjectures.CurveTrace.CoefficientComplex.normalizedSheafFunctor WeilConjectures.CurveTrace.CoefficientComplex.sectionsFunctor


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFr_secIso_inv_naturality {K L : CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) ℤ}
    (u : K ⟶ L) :
    (WeilConjectures.CurveTrace.CoefficientComplex.bicomplexFunctor Y).map u ≫ (WeilConjectures.CurveTrace.Trace.totalFrSecIso L).inv =
      (WeilConjectures.CurveTrace.Trace.totalFrSecIso K).inv ≫
        (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex
          (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y))).map ((WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor Y).map u) := by
  have hinv := (WeilConjectures.CurveTrace.Trace.totalFrSecFunctorIso (Y := Y)).inv.naturality u
  rw [Functor.comp_map] at hinv
  exact hinv


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFr_secIso_hom_naturality {K L : CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) ℤ}
    (u : K ⟶ L) :
    (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex
          (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y))).map ((WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor Y).map u) ≫
        (WeilConjectures.CurveTrace.Trace.totalFrSecIso L).hom =
      (WeilConjectures.CurveTrace.Trace.totalFrSecIso K).hom ≫ (WeilConjectures.CurveTrace.CoefficientComplex.bicomplexFunctor Y).map u := by
  have hhom := (WeilConjectures.CurveTrace.Trace.totalFrSecFunctorIso (Y := Y)).hom.naturality u
  rw [Functor.comp_map] at hhom
  exact hhom


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFrBic_naturality {K L : CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) ℤ} (u : K ⟶ L)
    (βK : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K)
    (βL : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L)
    (h : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).map u ≫ βL = βK ≫ u) :
    (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y))).map ((WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor Y).map u) ≫
        WeilConjectures.CurveTrace.Trace.totalFrBicomplex (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)) (FiniteFields.Etale.smallEtalePullback σ) (WeilConjectures.CurveTrace.Godement.sectionsPullback σ)
          ((WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor Y).obj L) (WeilConjectures.CurveTrace.Trace.totalFrPsi σ L βL) =
      WeilConjectures.CurveTrace.Trace.totalFrBicomplex (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)) (FiniteFields.Etale.smallEtalePullback σ) (WeilConjectures.CurveTrace.Godement.sectionsPullback σ)
          ((WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor Y).obj K) (WeilConjectures.CurveTrace.Trace.totalFrPsi σ K βK) ≫
        (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y))).map ((WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor Y).map u) :=
  WeilConjectures.CurveTrace.Trace.totalFrBicomplex_naturality (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)) (FiniteFields.Etale.smallEtalePullback σ) (WeilConjectures.CurveTrace.Godement.sectionsPullback σ)
    ((WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor Y).map u) (WeilConjectures.CurveTrace.Trace.totalFrPsi σ K βK) (WeilConjectures.CurveTrace.Trace.totalFrPsi σ L βL)
    (WeilConjectures.CurveTrace.Trace.totalFrPsi_naturality σ u βK βL h)


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFrSec_naturality {K L : CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) ℤ} (u : K ⟶ L)
    (βK : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K)
    (βL : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L)
    (h : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).map u ≫ βL = βK ≫ u) :
    (WeilConjectures.CurveTrace.CoefficientComplex.bicomplexFunctor Y).map u ≫ WeilConjectures.CurveTrace.Trace.totalFrSecBicomplex σ L βL =
      WeilConjectures.CurveTrace.Trace.totalFrSecBicomplex σ K βK ≫ (WeilConjectures.CurveTrace.CoefficientComplex.bicomplexFunctor Y).map u := by
  rw [reassoc_of% (WeilConjectures.CurveTrace.Trace.totalFr_secIso_inv_naturality u), reassoc_of% (WeilConjectures.CurveTrace.Trace.totalFrBic_naturality σ u βK βL h),
    WeilConjectures.CurveTrace.Trace.totalFr_secIso_hom_naturality u]
  simp only [Category.assoc]


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFrAb_naturality {K L : CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) ℤ} (u : K ⟶ L)
    (βK : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K)
    (βL : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ L)
    (h : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).map u ≫ βL = βK ≫ u) :
    (WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor Y).map u ≫ WeilConjectures.CurveTrace.Trace.totalFrAb σ L βL =
      WeilConjectures.CurveTrace.Trace.totalFrAb σ K βK ≫ (WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor Y).map u :=
  WeilConjectures.CurveTrace.Trace.totalFr_total_map_square ((WeilConjectures.CurveTrace.CoefficientComplex.bicomplexFunctor Y).map u) _ _ (WeilConjectures.CurveTrace.Trace.totalFrSec_naturality σ u βK βL h)


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFrLam_naturality {K L : WeilConjectures.CurveTrace.CoefficientComplex.Category Y n} (u : K ⟶ L)
    (βK : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj ⟶ K.obj)
    (βL : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj ⟶ L.obj)
    (h : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).map u.hom ≫ βL =
      βK ≫ u.hom) :
    (WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor Y n).map u ≫ WeilConjectures.CurveTrace.Trace.totalFrLam n σ L βL =
      WeilConjectures.CurveTrace.Trace.totalFrLam n σ K βK ≫ (WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor Y n).map u := by
  apply ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℤ)).map_injective
  have hV := WeilConjectures.CurveTrace.CoefficientComplex.forgetTotalIso_naturality Y n u
  rw [← Iso.eq_comp_inv] at hV
  simp only [Functor.map_comp, WeilConjectures.CurveTrace.Trace.totalFrLam, WeilConjectures.CurveTrace.zmodComplexMapLift_forget, hV, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% (WeilConjectures.CurveTrace.Trace.totalFrAb_naturality σ u.hom βK βL h)]

end TotalFrSheaf

end WeilConjectures.CurveTrace.Trace

end


