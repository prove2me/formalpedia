-- Prove2me | Definitions.hex_96.hex_a5.Def_WeilConjectures_CurveTrace_TraceCurveNativeSingleFrobeniusData
-- name    : WeilConjectures_CurveTrace_TraceCurveNativeSingleFrobeniusData
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:51:30.85748+00:00
-- url     : https://prove2.me/theorems/96a5c23f-412e-59e0-8014-51ee7b4efc9e
-- title:
--   Sheaf of $\mathbb Z/n$-modules on an open of a scheme over a finite field: Frobenius on its extension by zero over $\bar k$, as a sheaf and in the derived category; comparison of the two objects
-- statement:
--   Let $k$ be a field with algebraic closure $\bar k$, $f\colon X\to\operatorname{Spec}k$ a morphism of schemes, $j\colon Y\to X$ an open immersion, $n$ a natural number and $E$ a sheaf of $\mathbb Z/n$-modules on the small étale site of $Y$. Let $Y'$ be the geometric open attached to $j$, with projection $\varpi\colon Y'\to Y$ (`compactGeometricProjection`) and inclusion $j'\colon Y'\to X_{\bar k}$ (`compactGeometricInclusion`); `compactSingleCoefficient f j n E` is the sheaf $j'_!\varpi^*E$ of $\mathbb Z/n$-modules on $X_{\bar k}$.
--
--   - `Trace.Curve.compactSourceA`: the object of the bounded-below derived category of sheaves of $\mathbb Z/n$-modules on $X_{\bar k}$ obtained from $E$ placed in degree $0$ by the derived functors of $\varpi^*$ and of $j'_!$ (an abbreviation).
--   - `Trace.Curve.compactSourceWD`: an isomorphism, in the derived category, between `compactSourceA` and the class of `compactSingleCoefficient f j n E` placed in degree $0$.
--
--   Suppose moreover that $k$ is finite of characteristic $p$; let $\tau$ be the automorphism `Etale.tauSigma p f` of $X_{\bar k}$ and $\Phi$ the Frobenius automorphism `compactGeometricFrobenius p f j` of $Y'$, which forms a cartesian square with $j'$ (twice) and $\tau^{-1}$ and satisfies $\varpi\circ\Phi=\varpi$.
--
--   - `Trace.Curve.compactSourceBeta`: the morphism $(\tau^{-1})^*j'_!\varpi^*E\to j'_!\varpi^*E$ of sheaves of $\mathbb Z/n$-modules composed of the isomorphism exchanging extension by zero and pullback for that cartesian square (`nativeShriekPullbackIso`) and of $j'_!$ of the isomorphism $\Phi^*\varpi^*E\cong\varpi^*E$ (`coefficientDescentIso`).
--   - `Trace.Curve.compactSourceB`: the morphism from the image of `compactSourceA` under the derived functor of $(\tau^{-1})^*$ to `compactSourceA`, defined in the same way in the bounded-below derived category (`nativeShriekPullbackPlusIso`, `compactCoefficientFrobeniusPlusIso`).
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. The file declares $n\ne0$ as a variable. The file states no compatibility between these four objects. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[NeZero n]` is a hypothesis of no declaration of the file; `[Finite k]` is not a hypothesis of `compactSourceA`, `compactSourceWD`; `[CharP k p]` is not a hypothesis of `compactSourceA`, `compactSourceWD`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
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
import Mathlib.Algebra.Group.Equiv.Opposite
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
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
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
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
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
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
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
import Mathlib.Tactic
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
import Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_9c.hex_3f.Def_WeilConjectures_CurveTrace_TraceCurveNativeCompact
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_9b.hex_56.Def_WeilConjectures_TraceFormula_GlueNativeN1Data
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

open WeilConjectures.TraceFormula.Glue (singleComp2Iso)


set_option maxHeartbeats 400000

set_option Elab.async false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n] {k : Type} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p]
  {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsOpenImmersion j]
  (E : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


def _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta :
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p f))).obj (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E) ⟶
      WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E :=
  (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) (inv (WeilConjectures.Etale.tauSigma p f))
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j)
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p f j)).hom.app
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j)).obj E) ≫
    (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n).map
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientDescentIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j)
        (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p f j)).hom.app E)


abbrev _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSourceA : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.Etale.geom f) n) :=
  (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n).obj
    ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j))).obj
      (WeilConjectures.CurveTrace.Trace.singlePlus n E))


def _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSourceB :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p f)))).obj (WeilConjectures.CurveTrace.Trace.Curve.compactSourceA n f j E) ⟶
      WeilConjectures.CurveTrace.Trace.Curve.compactSourceA n f j E :=
  (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackPlusIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) (inv (WeilConjectures.Etale.tauSigma p f))
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j)
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p f j)).hom.app
      ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j))).obj
        (WeilConjectures.CurveTrace.Trace.singlePlus n E)) ≫
    (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n).map
      ((WeilConjectures.CurveTrace.CompactFrobenius.compactCoefficientFrobeniusPlusIso n p f j).hom.app (WeilConjectures.CurveTrace.Trace.singlePlus n E))


def _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSourceWD : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.Trace.Curve.compactSourceA n f j E) ≅
    DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E))) :=
  (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n).mapDerivedCategory.mapIso
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j)).mapDerivedCategoryFactors.app
        ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) (ComplexShape.up ℤ) 0).obj E)) ≪≫
    (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n).mapDerivedCategoryFactors.app
      (((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) (ComplexShape.up ℤ) 0).obj E)) ≪≫
    DerivedCategory.Q.mapIso (WeilConjectures.TraceFormula.Glue.singleComp2Iso (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j))
      (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n) E) ≪≫
    ((DerivedCategory.quotientCompQhIso (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.Etale.geom f) n)).app
      (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E)).obj).symm

end WeilConjectures.CurveTrace.Trace.Curve

end


