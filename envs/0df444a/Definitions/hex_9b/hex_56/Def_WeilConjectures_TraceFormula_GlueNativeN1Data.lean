-- Prove2me | Definitions.hex_9b.hex_56.Def_WeilConjectures_TraceFormula_GlueNativeN1Data
-- name    : WeilConjectures_TraceFormula_GlueNativeN1Data
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:58:15.616111+00:00
-- url     : https://prove2.me/theorems/9b56cbba-6f46-5f9a-9b92-8c531ac142ad
-- title:
--   The object $j_!\pi^*(\mathbb Z/n)$ on the geometric base change of a scheme over a finite field, with its Frobenius map and its identification with a sheaf in degree $0$
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $f\colon X\to\operatorname{Spec}k$ a $k$-scheme and $n$ a natural number. Sheaves are sheaves of $\mathbb Z/n$-modules on small étale sites. Write $X_{\bar k}$ for the base change, and $j$, $\pi$ for the inclusion and projection of the geometric open attached to the identity open immersion of $X$.
--
--   - `singleComp2Iso`: for additive functors $F_1$, $F_2$ between preadditive categories and an object $\Lambda_0$, the isomorphism between $F_2(F_1(\Lambda_0[0]))$ and $(F_2F_1\Lambda_0)[0]$, as complexes.
--   - `levelA`: the object of the bounded-below derived category of $X_{\bar k}$ obtained from the constant object $\mathbb Z/n$ on $X$ by derived pullback along $\pi$ and derived extension by zero along $j$ (an abbreviation).
--   - `levelB`: the Frobenius map of `levelA`: a morphism from its pullback along the Frobenius automorphism `frobAut p f` of $X_{\bar k}$ to itself, built from the base change isomorphism for extension by zero and the Frobenius descent isomorphism of pulled-back coefficients.
--   - `levelWD`: an isomorphism, in the derived category, between `levelA` and the class of the sheaf `levelSheaf n f` $=j_!\pi^*(\mathbb Z/n)$ placed in degree $0$. All declarations are in the namespace `TraceFormula.Glue`.
--
--   **Formalization Note.** Schemes and $k$ are in universe $0$. `levelWD` is defined as an explicit composite of four isomorphisms. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `levelA`, `levelWD`; `[CharP k p]` is not a hypothesis of `levelA`, `levelWD`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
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
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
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
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_a4.hex_53.Def_WeilConjectures_TraceFormula_GlueConst
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


open WeilConjectures.TraceFormula

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section SingleCoh

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Preadditive A] [Preadditive B] [Preadditive C] [HasZeroObject A] [HasZeroObject B]
  [HasZeroObject C] (F1 : A ⥤ B) (F2 : B ⥤ C) (G : C ⥤ C) (G' : B ⥤ B)
  [F1.Additive] [F2.Additive] [G.Additive] [G'.Additive]


def _root_.WeilConjectures.TraceFormula.Glue.singleComp2Iso (Λ₀ : A) :
    (F2.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((F1.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj Λ₀)) ≅
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (F2.obj (F1.obj Λ₀)) :=
  (F2.mapHomologicalComplex _).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F1 (ComplexShape.up ℤ) 0).app Λ₀) ≪≫
    (HomologicalComplex.singleMapHomologicalComplex F2 (ComplexShape.up ℤ) 0).app (F1.obj Λ₀)

end SingleCoh

section N1

variable (n : ℕ) {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k))


abbrev _root_.WeilConjectures.TraceFormula.Glue.levelA : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.Etale.geom f) n) :=
  (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f (𝟙 X)) n).obj
    ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f (𝟙 X)))).obj
      (WeilConjectures.CurveTrace.Trace.constPlus n X))


def _root_.WeilConjectures.TraceFormula.Glue.levelB :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.TraceFormula.Noether.frobAut p f).hom)).obj (WeilConjectures.TraceFormula.Glue.levelA n f) ⟶
      WeilConjectures.TraceFormula.Glue.levelA n f :=
  (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackPlusIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f (𝟙 X)) (WeilConjectures.TraceFormula.Noether.frobAut p f).hom
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f (𝟙 X)).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f (𝟙 X))
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p f (𝟙 X))).hom.app
      ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f (𝟙 X)))).obj
        (WeilConjectures.CurveTrace.Trace.constPlus n X)) ≫
    (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f (𝟙 X)) n).map
      ((WeilConjectures.CurveTrace.CompactFrobenius.compactCoefficientFrobeniusPlusIso n p f (𝟙 X)).hom.app (WeilConjectures.CurveTrace.Trace.constPlus n X))


def _root_.WeilConjectures.TraceFormula.Glue.levelWD : DerivedCategory.Plus.ι.obj (WeilConjectures.TraceFormula.Glue.levelA n f) ≅
    DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.TraceFormula.Glue.levelSheaf n f))) :=
  (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f (𝟙 X)) n).mapDerivedCategory.mapIso
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f (𝟙 X))).mapDerivedCategoryFactors.app
        ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) 0).obj (WeilConjectures.CurveTrace.Trace.constSheaf n X))) ≪≫
    (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f (𝟙 X)) n).mapDerivedCategoryFactors.app
      (((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f (𝟙 X))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) 0).obj (WeilConjectures.CurveTrace.Trace.constSheaf n X))) ≪≫
    DerivedCategory.Q.mapIso (WeilConjectures.TraceFormula.Glue.singleComp2Iso (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f (𝟙 X)))
      (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f (𝟙 X)) n) (WeilConjectures.CurveTrace.Trace.constSheaf n X)) ≪≫
    ((DerivedCategory.quotientCompQhIso (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.Etale.geom f) n)).app
      (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.TraceFormula.Glue.levelSheaf n f)).obj).symm

end N1

end WeilConjectures.TraceFormula.Glue

end


