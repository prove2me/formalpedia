-- Prove2me | Definitions.hex_0b.hex_4e.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockCocone
-- name    : WeilConjectures_CurveTrace_TwistRootFrameBlockCocone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T13:18:41.18815+00:00
-- url     : https://prove2.me/theorems/0b4e6914-7b4b-57b7-aa16-6288a63cda12
-- title:
--   Frame cover of an open of a curve over a finite field, under the hypotheses stated below: the automorphism of a geometric component and its extension to the compactification lie over Frobenius powers
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P$, and $G$ the group of additive automorphisms of $M$. Let $\tau$ be the automorphism `Etale.tauSigma p c` of $X_{\bar k}$, $\bar\jmath\colon U_{\bar k}\to X_{\bar k}$ the inclusion (`openInclusion`), $P'=P\times_UU_{\bar k}$ the geometric frame cover (`frameTotal`) with finite projection $q\colon P'\to U_{\bar k}$ (`frameProjection`), and $\Phi_U$, $\Phi_P$ the Frobenius automorphisms `frameOpenFrobenius` of $U_{\bar k}$ and `frameCoverFrobenius` of $P'$. Suppose `Nat.card k = p ^ e`. For $g\in G$ and a natural number $r$, let `frameMixedAut` be the automorphism of the base change of $P$ to $\bar k$ given by the deck transformation of $g$ composed with the $r$-th power of Frobenius, $s$ a connected component fixed by the induced permutation, with open subscheme $P_s$, and `frameMixedComponentAut` the restriction to $P_s$.
--
--   - `Twist.componentOpenToOpen_mixed`: if $c$ is proper, `frameMixedComponentAut` followed by the map `componentOpenToOpen c U R s` from $P_s$ to $U_{\bar k}$ equals that map followed by $\Phi_U^r$.
--   - `Twist.componentReturn_over`: if $c$ is proper, smooth of relative dimension $1$ and geometrically integral, with chosen compactification $(C,d,j,f)$ of $P_s$ and automorphism `componentReturn` of $C$, then `componentReturn` followed by $f\colon C\to X_{\bar k}$ equals $f$ followed by the $r$-th power of $\tau^{-1}$.
--   - `Twist.frameCoconeQuasiCompact`, `frameCoconeSmooth`, `frameCoconeNoetherian`, `frameCoconeComponentNonempty`: four local instances (quasi-compactness and smoothness of $U$ over $k$, Noetherianity of the base change of $P$, nonemptiness of $P_s$).
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. The first theorem omits explicitly smoothness and geometric integrality of $c$ and includes the cardinality hypothesis. The file declares a prime $\ell\ne p$ and an integer $\nu$ as variables that no declaration uses. The name of the bundle is broader than its content. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `componentOpenToOpen_mixed`; `[GeometricallyIntegral c]` is not a hypothesis of `componentOpenToOpen_mixed`; `(hℓp : ℓ ≠ p)` is a hypothesis of no declaration of the file.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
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
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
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
import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
import Mathlib.CategoryTheory.Adjunction.Basic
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
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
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
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Cardinality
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
import Mathlib.RingTheory.Kaehler.Basic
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
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_93.hex_f4.Def_WeilConjectures_CurveTrace_PerfectHomotopySquarePowers
import Definitions.hex_0b.hex_66.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsCompactModels
import Definitions.hex_a0.hex_18.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsComparisonActions
import Definitions.hex_81.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrameNativeCoproduct
import Definitions.hex_fe.hex_39.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameNativeWeighted
import Definitions.hex_98.hex_f6.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
import Definitions.hex_b4.hex_6c.Def_WeilConjectures_CurveTrace_TraceCurveFinalTwistCoverMixed
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
import Definitions.hex_09.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootComponentPiece
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalCompactModels
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.perfectParallelComponentsCurvesIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceGeomNoetherian

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism


open WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (inclusion componentToOpen)

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
  WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
  WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective

local instance _root_.WeilConjectures.CurveTrace.Twist.frameCoconeQuasiCompact : QuasiCompact (U.ι ≫ c) := by
  have := LocallyOfFiniteType.isLocallyNoetherian c
  infer_instance

local instance _root_.WeilConjectures.CurveTrace.Twist.frameCoconeSmooth : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
  smoothOfRelativeDimension_comp (n := 0) (m := 1) U.ι c

local instance _root_.WeilConjectures.CurveTrace.Twist.frameCoconeNoetherian : IsNoetherian (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.geometricFrameNoetherian (U.ι ≫ c) R

local instance _root_.WeilConjectures.CurveTrace.Twist.frameCoconeComponentNonempty
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    Nonempty (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme :=
  (WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral (U.ι ≫ c) R s).nonempty

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (frameComponentNative descendedPerfectComponentNativeIso Index enumeration frameTotal_noetherian)

variable (e : ℕ) (he : Nat.card k = p ^ e) (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

omit [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] in
include he in

theorem _root_.WeilConjectures.CurveTrace.Twist.componentOpenToOpen_mixed (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs).hom ≫ WeilConjectures.CurveTrace.Twist.componentOpenToOpen c U R s =
      WeilConjectures.CurveTrace.Twist.componentOpenToOpen c U R s ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U ^ r).hom := by
  have hι : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι = (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).inv ≫
      WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom := by
    rw [Iso.eq_inv_comp, WeilConjectures.CurveTrace.Twist.pieceComponentIso_fac]
  have hto : WeilConjectures.CurveTrace.Twist.componentOpenToOpen c U R s =
      (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).inv ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R := by
    rw [hι]
    simp only [WeilConjectures.CurveTrace.Twist.componentOpenToOpen, WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen, Category.assoc, Iso.hom_inv_id_assoc]
  have hmix := WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_mixed c U R p e he g r
  have hmix' : (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).inv ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd * WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom =
      (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck (U.ι ≫ c) R g.toAdd * WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius (U.ι ≫ c) R p ^ r).hom ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hmix, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hto, ← Category.assoc, WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut_inclusion, Category.assoc, Category.assoc,
    ← reassoc_of% hmix', WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverMixed_square]
  simp only [Category.assoc]


theorem _root_.WeilConjectures.CurveTrace.Twist.componentReturn_over (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs).hom ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f =
      (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f ≫ (End.of (inv (WeilConjectures.Etale.tauSigma p c)) ^ r) := by
  have hO : (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U ^ r).hom ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) =
      WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) ≫ (End.of (inv (WeilConjectures.Etale.tauSigma p c)) ^ r) := by
    have h₁ : (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U ^ r).hom = (End.of (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius p c U).hom) ^ r :=
      (Aut.toEnd (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpen c U)).map_pow _ r
    rw [h₁]
    exact WeilConjectures.CurveTrace.end_square_pow _ _ _ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpenFrobenius_inclusion p c U) r
  have : IsDominant (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j :=
    ⟨(WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have h1 := WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he g.toAdd r s hs
  have h2 := (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).hjf
  have h3 := WeilConjectures.CurveTrace.Twist.componentOpenToOpen_mixed c U R p e he g r s hs
  have : IsSeparated (WeilConjectures.Etale.geomToSpec c) := inferInstance
  have : (WeilConjectures.Etale.geom c).IsSeparated := ⟨by
    rw [show terminal.from (WeilConjectures.Etale.geom c) = WeilConjectures.Etale.geomToSpec c ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance⟩
  refine ext_of_isDominant (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j ?_
  conv_rhs => rw [← Category.assoc, h2, Category.assoc]
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, h3, Category.assoc, hO]

end WeilConjectures.CurveTrace.Twist

end


