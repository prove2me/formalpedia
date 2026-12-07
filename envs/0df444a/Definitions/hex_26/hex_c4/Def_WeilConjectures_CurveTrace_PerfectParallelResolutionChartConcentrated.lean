-- Prove2me | Definitions.hex_26.hex_c4.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartConcentrated
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartConcentrated
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:01.675104+00:00
-- url     : https://prove2.me/theorems/26c492c5-bab8-523f-875f-28954519f1c9
-- title:
--   An object of the derived category of sheaves of $\mathbb Z/n$-modules concentrated in one degree is represented by its cohomology sheaf placed in that degree
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `Sheaves X n` is the category of sheaves of $\mathbb Z/n$-modules on the small étale site of $X$; complexes are cochain complexes in it indexed by $\mathbb Z$. Let $K$ be an object of the derived category that is cohomologically bounded below and above by the same integer $a$.
--
--   - `concentratedSingleIso`: a chosen isomorphism between the object with $H^a(K)$ in degree $a$ and $K$.
--   - `concentratedComplex`: the complex with the sheaf $H^a(K)$ in degree $a$.
--   - `concentratedComparison`: the isomorphism between its class in the derived category and $K$.
--   - `concentratedComplex_strictlyGE`, `concentratedComplex_strictlyLE`: this complex is zero below and above degree $a$.
--   - `concentratedComplex_term_constructible`: if $H^a(K)$ is constructible torsion (as an abelian sheaf), every term of the complex is.
--   - `concentratedComplex_term_flatStalks`: if $H^a(K)$ has flat stalks, every term of the complex has.
--
--   All declarations are in the namespace `ResolutionChart`.
--
--   **Formalization Note.** Schemes are in universe $0$. The isomorphism is obtained by choice from an existence statement of Mathlib. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[K.IsGE a]` is not a hypothesis of `concentratedComplex`; `[K.IsLE a]` is not a hypothesis of `concentratedComplex`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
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
import Definitions.hex_63.hex_f5.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFlatOperations
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients HomologicalComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable (K : DerivedCategory (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) (a : ℤ) [K.IsGE a] [K.IsLE a]


def _root_.WeilConjectures.CurveTrace.ResolutionChart.concentratedSingleIso :
    (DerivedCategory.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K) ≅ K := by
  let hx := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K a
  let F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n := hx.choose
  let e : K ≅ (DerivedCategory.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj F :=
    Classical.choice hx.choose_spec
  let h : (DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K ≅ F :=
    (DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).app F
  exact (DerivedCategory.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).mapIso h ≪≫ e.symm


def _root_.WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ :=
  (single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) a).obj
    ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K)

def _root_.WeilConjectures.CurveTrace.ResolutionChart.concentratedComparison : DerivedCategory.Q.obj (WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex K a) ≅ K :=
  WeilConjectures.CurveTrace.ResolutionChart.concentratedSingleIso K a

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_strictlyGE : (WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex K a).IsStrictlyGE a := by
  change CochainComplex.IsStrictlyGE ((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) a).obj
    ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K)) a
  infer_instance

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_strictlyLE : (WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex K a).IsStrictlyLE a := by
  change CochainComplex.IsStrictlyLE ((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) a).obj
    ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K)) a
  infer_instance

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_term_constructible
    (hH : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K))) (i : ℤ) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex K a).X i)) := by
  by_cases hi : i = a
  · exact (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso
      (singleObjXIsoOfEq (ComplexShape.up ℤ) a _ i hi))).mpr hH
  · exact WeilConjectures.CurveTrace.ResolutionChart.coefficientConstructible_of_isZero (isZero_single_obj_X _ _ _ _ hi)


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_term_flatStalks
    (hH : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K))) (i : ℤ) :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex K a).X i)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n ((WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex K a).X i)) := by
  by_cases hi : i = a
  · exact WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_iso (singleObjXIsoOfEq (ComplexShape.up ℤ) a _ i hi) hH
  · exact WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_isZero (isZero_single_obj_X _ _ _ _ hi)

end WeilConjectures.CurveTrace.ResolutionChart

end


