-- Prove2me | Definitions.hex_aa.hex_f4.Def_WeilConjectures_CurveTrace_TwistRootFrameCoefficientFrobenius
-- name    : WeilConjectures_CurveTrace_TwistRootFrameCoefficientFrobenius
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:56:47.514278+00:00
-- url     : https://prove2.me/theorems/aaf414b4-e49e-569f-8de3-af59d3f6a3b9
-- title:
--   The Frobenius map on the sheaf $j_!q_*(\mathbb Z/n)$ of the geometric frame cover of an open over a finite field, and its agreement with the Frobenius descent isomorphism of the pulled-back sheaf
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P\to U$, and $n$ a natural number. Suppose $k$ has characteristic $p$. Let $X_{\bar k}$ be the base change of $X$, $\tau$ the automorphism `Etale.tauSigma p c` of $X_{\bar k}$, $U_{\bar k}$ the base change of $U$ with inclusion $\bar\jmath\colon U_{\bar k}\to X_{\bar k}$ (`openInclusion`), $P_{\bar k}=P\times_UU_{\bar k}$ (`frameTotal`) with finite projection $q\colon P_{\bar k}\to U_{\bar k}$ (`frameProjection`) and projection $\varpi\colon P_{\bar k}\to P$ (`coverProjection`); let $\Phi_U$ and $\Phi_P$ be the Frobenius automorphisms `frameOpenFrobenius` of $U_{\bar k}$ and `frameCoverFrobenius` of $P_{\bar k}$. The sheaf `geometricFrameFiniteSupport c U R n` is $\bar\jmath_!q_*\underline{\mathbb Z/n}$ on $X_{\bar k}$.
--
--   - `Twist.frameCoverFrobenius_coverProjection`: $\varpi\circ\Phi_P=\varpi$.
--   - `Twist.frameOpenFrobenius_isPullback`: the square formed by $\Phi_U$, $\bar\jmath$, $\bar\jmath$ and $\tau^{-1}$ is cartesian.
--   - `Twist.frameCoverFrobenius_isPullback`: the square formed by $\Phi_P$, $q$, $q$ and $\Phi_U$ is cartesian.
--   - `Twist.frameCoverDescentCoefficient`: the morphism $\Phi_P^*\underline{\mathbb Z/n}\to\underline{\mathbb Z/n}$ of constant sheaves on $P_{\bar k}$ obtained from the identification of $\underline{\mathbb Z/n}$ on $P_{\bar k}$ with the pullback along $\varpi$ of the constant sheaf on $P$ and from the isomorphism $\Phi_P^*\varpi^*\cong\varpi^*$ (`PullbackCoh.descIso`).
--   - `Twist.frameFrobeniusCoefficient`: the morphism $(\tau^{-1})^*\bar\jmath_!q_*\underline{\mathbb Z/n}\to\bar\jmath_!q_*\underline{\mathbb Z/n}$ composed of `shriekCartesianIso` of the first cartesian square, and of $\bar\jmath_!$ of the base change map of the second cartesian square followed by $q_*$ of `frameCoverDescentCoefficient`.
--   - `Twist.descendedFrobenius_frameSupport`: under the isomorphism `descendedFrameFiniteSupportIso` between the pullback to $X_{\bar k}$ of the sheaf `FrameShriek.coefficients U R n` (the extension by zero to $X$ of the regular sheaf of the cover) and `geometricFrameFiniteSupport`, the Frobenius descent isomorphism `descendedFrobeniusIso` of the former corresponds to `frameFrobeniusCoefficient`.
--   - `Twist.frameCoeffProjectionFinite`: a local instance, $q$ is finite.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. No hypothesis on $n$ is made.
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
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_5e.hex_b8.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSemilinear
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_05.hex_85.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSourceHeavy1
import Definitions.hex_a3.hex_be.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_e9.hex_82.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsComparisonSource
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_23.hex_46.Def_WeilConjectures_CurveTrace_TraceCurveBaseChangeDescent
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh
import Definitions.hex_cf.hex_e6.Def_WeilConjectures_CurveTrace_TwistRootShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_51.hex_cc.Thm_WeilConjectures_CurveTrace_Twist_bcMap_descent
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameFinite

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.ParallelComponents.Pasting

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (n : ℕ)

local instance _root_.WeilConjectures.CurveTrace.Twist.frameCoeffProjectionFinite : IsFinite (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) := by
  have : IsFinite R.P.hom := R.finite_projection
  infer_instance

theorem _root_.WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_coverProjection :
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)) =
      WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)) := by
  simp [WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius, WeilConjectures.CurveTrace.ParallelComponents.Comparison.pullbackRightAut, WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection, pullback.map]

theorem _root_.WeilConjectures.CurveTrace.Twist.frameOpenFrobenius_isPullback :
    IsPullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (inv (WeilConjectures.Etale.tauSigma p c)) :=
  IsPullback.of_horiz_isIso ⟨WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius_inclusion p c U⟩

theorem _root_.WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_isPullback :
    IsPullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom :=
  WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteSemilinearSquare (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U)
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius_square p c U R)


def _root_.WeilConjectures.CurveTrace.Twist.frameCoverDescentCoefficient :
    (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom).obj
        (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ⟶
      WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n) :=
  (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom).map
      (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
        (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).inv ≫
    (WeilConjectures.CurveTrace.PullbackCoh.descIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom (WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_coverProjection p c U R)).hom.app
        (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫
    (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
      (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).hom


def _root_.WeilConjectures.CurveTrace.Twist.frameFrobeniusCoefficient :
    (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).obj (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) ⟶
      WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n :=
  (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (inv (WeilConjectures.Etale.tauSigma p c))
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
      (WeilConjectures.CurveTrace.Twist.frameOpenFrobenius_isPullback p c U)).hom.app
        ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).obj
          (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))) ≫
    (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
      ((WeilConjectures.Etale.bcMap (WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_isPullback p c U R)).app
          (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫
        (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).map
          (WeilConjectures.CurveTrace.Twist.frameCoverDescentCoefficient p c U R n))


theorem _root_.WeilConjectures.CurveTrace.Twist.descendedFrobenius_frameSupport :
    (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map (WeilConjectures.CurveTrace.ParallelComponents.Comparison.descendedFrameFiniteSupportIso c U R n).hom ≫
        WeilConjectures.CurveTrace.Twist.frameFrobeniusCoefficient p c U R n =
      (WeilConjectures.CurveTrace.descendedFrobeniusIso p c).hom.app (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.descendedFrameFiniteSupportIso c U R n).hom := by
  have hσ := WeilConjectures.CurveTrace.inverseTau_comp_projection p c
  have hd : WeilConjectures.CurveTrace.descendedFrobeniusIso p c =
      WeilConjectures.CurveTrace.PullbackCoh.descIso (pullback.fst c (WeilConjectures.Etale.toBase k)) (inv (WeilConjectures.Etale.tauSigma p c)) hσ := rfl
  rw [hd]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Comparison.descendedFrameFiniteSupportIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFiniteSupportFunctorIso_hom, WeilConjectures.CurveTrace.Twist.shriekBaseChangeIso_eq_cartesian, WeilConjectures.Etale.bcIso, asIso_hom,
    Category.assoc]
  rw [← (WeilConjectures.CurveTrace.PullbackCoh.descIso (pullback.fst c (WeilConjectures.Etale.toBase k)) (inv (WeilConjectures.Etale.tauSigma p c)) hσ).hom.naturality_assoc]
  simp only [Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc]
  congr 1
  rw [← reassoc_of% (WeilConjectures.CurveTrace.Trace.Curve.shriekCartesianIso_descent U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openProjection U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
    (IsPullback.of_hasPullback U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (inv (WeilConjectures.Etale.tauSigma p c))
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom (WeilConjectures.CurveTrace.Twist.frameOpenFrobenius_isPullback p c U) hσ
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius_projection p c U)
    ((FiniteFields.Etale.smallEtalePushforward R.P.hom).obj (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))))]
  congr 1
  have hv : (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom).map
        (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
          (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).hom ≫ WeilConjectures.CurveTrace.Twist.frameCoverDescentCoefficient p c U R n =
      (WeilConjectures.CurveTrace.PullbackCoh.descIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom (WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_coverProjection p c U R)).hom.app
          (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫
        (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
          (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).hom := by
    simp only [WeilConjectures.CurveTrace.Twist.frameCoverDescentCoefficient, ← CategoryTheory.Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have nb := (WeilConjectures.Etale.bcMap (WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_isPullback p c U R)).naturality
    (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
      (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).hom
  simp only [Functor.comp_map] at nb
  have hdesc := WeilConjectures.CurveTrace.Twist.bcMap_descent (IsPullback.of_hasPullback R.P.hom
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openProjection U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))))
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom
    (WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_isPullback p c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius_projection p c U)
    (WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_coverProjection p c U R) (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))
  have inner : (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom).map
        ((WeilConjectures.Etale.bcMap (IsPullback.of_hasPullback R.P.hom
          (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openProjection U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))))).app
            (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫
          (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
            (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
              (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).hom) ≫
        (WeilConjectures.Etale.bcMap (WeilConjectures.CurveTrace.Twist.frameCoverFrobenius_isPullback p c U R)).app
          (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫
        (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).map (WeilConjectures.CurveTrace.Twist.frameCoverDescentCoefficient p c U R n) =
      (WeilConjectures.CurveTrace.PullbackCoh.descIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openProjection U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
          (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius_projection p c U)).hom.app
          ((FiniteFields.Etale.smallEtalePushforward R.P.hom).obj (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))) ≫
        (WeilConjectures.Etale.bcMap (IsPullback.of_hasPullback R.P.hom
          (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openProjection U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))))).app
            (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫
        (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
          (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
            (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).hom := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% nb,
      ← CategoryTheory.Functor.map_comp, hv, CategoryTheory.Functor.map_comp, ← reassoc_of% hdesc]
  have nsh := (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
      (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.CurveTrace.Twist.frameOpenFrobenius_isPullback p c U)).hom.naturality
    ((WeilConjectures.Etale.bcMap (IsPullback.of_hasPullback R.P.hom
          (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openProjection U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))))).app
            (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫
          (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
            (WeilConjectures.Etale.constIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.coverProjection U.ι R.P.hom (pullback.fst c (WeilConjectures.Etale.toBase k)))
              (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).hom)
  simp only [Functor.comp_map] at nsh
  rw [WeilConjectures.CurveTrace.Twist.frameFrobeniusCoefficient, ← CategoryTheory.Functor.map_comp_assoc,
    ← CategoryTheory.Functor.map_comp (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))))
      ((WeilConjectures.Etale.bcMap (IsPullback.of_hasPullback R.P.hom
          (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openProjection U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))))).app
            (WeilConjectures.Etale.const R.P.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))), reassoc_of% nsh]
  congr 1
  simp only [← CategoryTheory.Functor.map_comp]
  congr 1

end WeilConjectures.CurveTrace.Twist

end


