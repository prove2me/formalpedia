-- Prove2me | Definitions.hex_8e.hex_82.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartAppendProperties
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartAppendProperties
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:38.920478+00:00
-- url     : https://prove2.me/theorems/8e8265e1-d274-59fa-a446-816931807c48
-- title:
--   The complex obtained by appending a top term to a model of a mapping cone: constructible terms, flat stalks, degree bounds, comparison with the original complex in the derived category
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. Sheaves of $\mathbb Z/n$-modules are taken on the small étale site of $X$ and form the category `Coefficients.Sheaves X n`; `Coefficients.forgetFunctor` sends such a sheaf to its underlying abelian sheaf. A sheaf is constructible torsion if its underlying abelian sheaf satisfies `IsConstructibleTorsion`, and has flat stalks if its underlying abelian sheaf satisfies `FlatStalks`.
--
--   Let $C$ be a complex of sheaves of $\mathbb Z/n$-modules, $b$ an integer, $F$ a sheaf, $u$ a morphism from $F$ placed in degree $b$ to $C$, $P$ a complex with zero terms above degree $b-1$, and $e$ an isomorphism in the derived category between the classes of $P$ and of the mapping cone of $u$. The complex `appendedComplex C b F u P e` is the mapping cocone of `appendDifferential`, defined in another bundle.
--
--   - `ResolutionChart.appendedComplex_term_constructible`: if every term of $P$ and $F$ are constructible torsion, every term of `appendedComplex` is.
--   - `ResolutionChart.appendedComplex_term_flatStalks`: if every term of $P$ and $F$ have flat stalks, every term of `appendedComplex` has.
--
--   Suppose now $X$ Noetherian and $H^b(C)$ constructible torsion, let `topSource` and `topSingleMap` be the sheaf and the morphism from it, placed in degree $b$, to $C$ defined in another bundle, and let $e_P$ be an isomorphism between the classes of $P$ and of the mapping cone of `topSingleMap`.
--
--   - `ResolutionChart.topAppendedComplex`: `appendedComplex` for $F=$ `topSource` and $u=$ `topSingleMap`.
--   - `ResolutionChart.topAppendedComparison`: the isomorphism, in the derived category, between the class of `topAppendedComplex` and the class of $C$ given by `appendedComparison`.
--   - `ResolutionChart.topAppendedComplex_term_constructible`: if $n\ne0$ and every term of $P$ is constructible torsion, every term of `topAppendedComplex` is.
--   - `ResolutionChart.topAppendedComplex_term_flatStalks`: if every term of $P$ has flat stalks, every term of `topAppendedComplex` has.
--   - `ResolutionChart.topAppendedComplex_strictlyLE`: the terms of `topAppendedComplex` vanish above degree $b$.
--   - `ResolutionChart.topAppendedComplex_strictlyGE`: if the terms of $P$ vanish below degree $a$ and $a\le b$, the terms of `topAppendedComplex` vanish below degree $a$.
--
--   **Formalization Note.** $X$ is in universe $0$. A local instance provides binary biproducts in the category of sheaves of $\mathbb Z/n$-modules. The hypothesis that $X$ is Noetherian is the Mathlib class `IsNoetherian`. The file also declares the local instance `appendPropertiesBinaryBiproducts`, not named above.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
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
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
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
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_9e.hex_99.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartAppend
import Definitions.hex_63.hex_f5.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFlatOperations
import Definitions.hex_6b.hex_71.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopGenerators
import Definitions.hex_21.hex_27.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopProducer
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.ResolutionChart.appendBinaryBiproducts

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients HomologicalComplex CochainComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.appendPropertiesBinaryBiproducts : HasBinaryBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) := Abelian.hasBinaryBiproducts

variable (C : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (b : ℤ) (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)
  (u : (single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) b).obj F ⟶ C)
  (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) [P.IsStrictlyLE (b - 1)]
  (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj (mappingCone u))


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_term_constructible
    (hP : ∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (P.X i)))
    (hF : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F)) (i : ℤ) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b F u P e).X i)) := by
  have hs : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      (((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) (b - 1)).obj F).X (i - 1))) := by
    by_cases hi : i - 1 = b - 1
    · exact (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso
        (singleObjXIsoOfEq (ComplexShape.up ℤ) (b - 1) F (i - 1) hi))).mpr hF
    · exact WeilConjectures.CurveTrace.ResolutionChart.coefficientConstructible_of_isZero (isZero_single_obj_X _ _ _ _ hi)
  exact (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso
    (WeilConjectures.CurveTrace.ResolutionChart.appendedTermIso C b F u P e i))).mpr (WeilConjectures.CurveTrace.ResolutionChart.coefficientConstructible_biprod (hP i) hs)


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_term_flatStalks
    (hP : ∀ i, WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (P.X i)) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (P.X i)))
    (hF : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F)) (i : ℤ) :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b F u P e).X i)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n ((WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b F u P e).X i)) := by
  have hs : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      (((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) (b - 1)).obj F).X (i - 1))) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) (b - 1)).obj F).X (i - 1))) := by
    by_cases hi : i - 1 = b - 1
    · exact WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_iso
        (singleObjXIsoOfEq (ComplexShape.up ℤ) (b - 1) F (i - 1) hi) hF
    · exact WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_isZero (isZero_single_obj_X _ _ _ _ hi)
  exact WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_iso (WeilConjectures.CurveTrace.ResolutionChart.appendedTermIso C b F u P e i)
    (WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_biprod (hP i) hs)

section ActualTop

variable [IsNoetherian X]
  (hH : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b)))
  (eP : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj (mappingCone (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH)))


def _root_.WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ :=
  WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH) (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) P eP

def _root_.WeilConjectures.CurveTrace.ResolutionChart.topAppendedComparison : DerivedCategory.Q.obj (WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex C b P hH eP) ≅
    DerivedCategory.Q.obj C :=
  WeilConjectures.CurveTrace.ResolutionChart.appendedComparison C b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH) (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) P eP

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex_term_constructible [NeZero n]
    (hP : ∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (P.X i))) (i : ℤ) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex C b P hH eP).X i)) :=
  WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_term_constructible C b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH) (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) P eP hP
    (WeilConjectures.CurveTrace.ResolutionChart.topSource_constructible C b hH) i

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex_term_flatStalks
    (hP : ∀ i, WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (P.X i)) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (P.X i))) (i : ℤ) :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex C b P hH eP).X i)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n ((WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex C b P hH eP).X i)) :=
  WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_term_flatStalks C b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH) (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) P eP hP
    (WeilConjectures.CurveTrace.ResolutionChart.topSource_flatStalks C b hH) i

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex_strictlyLE : (WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex C b P hH eP).IsStrictlyLE b :=
  WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_strictlyLE C b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH) (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) P eP

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex_strictlyGE (a : ℤ) [P.IsStrictlyGE a] (hab : a ≤ b) :
    (WeilConjectures.CurveTrace.ResolutionChart.topAppendedComplex C b P hH eP).IsStrictlyGE a :=
  WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_strictlyGE C b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH) (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) P eP a hab

end ActualTop

end WeilConjectures.CurveTrace.ResolutionChart

end


