-- Prove2me | Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
-- name    : WeilConjectures_CurveTrace_TwistRootComponentCompactification
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:34:59.653068+00:00
-- url     : https://prove2.me/theorems/1725b223-b1d2-55a1-ad3f-2555e05c2e43
-- title:
--   Frame cover of an open of a curve over a finite field, under the hypotheses stated below: a chosen compactification of each geometric component and an automorphism of it extending deck and Frobenius
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$ with inclusion $\iota$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P$, and $G$ the group of additive automorphisms of $M$. Let $P_{\bar k}$ be the base change of $P$ to $\bar k$ (for the structure morphism `frameStructure (U.ι ≫ c) R`), and for a connected component $s$ of $P_{\bar k}$ let $P_s$ be its open subscheme `componentOpen s`.
--
--   - `Twist.ComponentCompactification`: for $c$ proper and smooth of relative dimension $1$ and a component $s$, the structure consisting of an integral scheme $C$, a proper morphism $d\colon C\to\operatorname{Spec}\bar k$ smooth of relative dimension $1$, an open immersion $j\colon P_s\to C$ with $d\circ j$ the structure morphism of $P_s$, and a finite morphism $f\colon C\to X_{\bar k}$ over $\operatorname{Spec}\bar k$ whose composite with $j$ is the map from $P_s$ to $U_{\bar k}$ followed by the inclusion into $X_{\bar k}$. Integrality and properness are registered as instances.
--   - `Twist.componentCompactification`: if moreover $c$ is geometrically integral, a chosen such structure for each component $s$, obtained from `componentFiniteCompactification_exists`.
--
--   Suppose moreover that $k$ has characteristic $p$ and `Nat.card k = p ^ e`. For an additive automorphism $a$ of $M$ and a natural number $r$, `frameMixedAut` is the automorphism of $P_{\bar k}$ given by the deck transformation of $a$ composed with the $r$-th power of Frobenius; let $s$ be a component fixed by the induced permutation of components, `frameMixedComponentAut` the restriction to $P_s$, and `rootBaseAut p e r` the $r$-th power of the automorphism of $\operatorname{Spec}\bar k$ attached to Frobenius.
--
--   - `Twist.componentReturn_base`: `frameMixedComponentAut` followed by $d\circ j$ equals $d\circ j$ followed by `rootBaseAut p e r`.
--   - `Twist.componentReturn`: the automorphism of $C$ given by `CurveExtension.compactifiedSemilinearAut` for these data.
--   - `Twist.componentReturn_open`: $j$ followed by `componentReturn` equals `frameMixedComponentAut` followed by $j$.
--   - `Twist.componentCocone`: for a prime $\ell\ne p$ and a natural number $\nu$, the complex `constantOpenCocone` for the closed complement of $P_s$ in $C$, the morphism $d$ and the coefficient module $\mathbb Z/\ell^{\nu+1}$ (an abbreviation).
--   - `Twist.blocksQuasiCompact`, `blocksSmooth`, `blocksNoetherian`, `blocksComponentIntegral`, `blocksComponentNonempty`, `blocksBoundaryFinite`, `blocksLevelNeZero`: seven local instances (quasi-compactness and smoothness of $U$ over $k$, Noetherianity of $P_{\bar k}$, integrality and nonemptiness of $P_s$, finiteness over $\bar k$ of the reduced complement of a nonempty open of a smooth proper integral curve, and $\ell^{\nu+1}\ne0$).
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`; $\bar k$ is Mathlib's `AlgebraicClosure k`. The choice is made by `Classical.choice`. The hypothesis `Nat.card k = p ^ e` is included explicitly in `componentReturn_base`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[CharP k p]` is not a hypothesis of `componentCompactification`; `(he : Nat.card k = p ^ e)` is not a hypothesis of `componentCocone`.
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
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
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
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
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
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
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
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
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
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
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
import Definitions.hex_80.hex_6c.Def_WeilConjectures_CurveTrace_LccCompactificationAction
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_fe.hex_39.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameNativeWeighted
import Definitions.hex_98.hex_f6.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_8d.hex_de.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedFinite
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_09.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootComponentPiece
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
import Definitions.hex_2d.hex_b3.Def_WeilConjectures_CurveTrace_TwistRootFrameComponent
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.perfectParallelComponentsCurvesIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceGeomNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceSmooth

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism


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

local instance _root_.WeilConjectures.CurveTrace.Twist.blocksQuasiCompact : QuasiCompact (U.ι ≫ c) := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian c
  infer_instance

local instance _root_.WeilConjectures.CurveTrace.Twist.blocksSmooth : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
  smoothOfRelativeDimension_comp (n := 0) (m := 1) U.ι c

local instance _root_.WeilConjectures.CurveTrace.Twist.blocksNoetherian : IsNoetherian (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.geometricFrameNoetherian (U.ι ≫ c) R

local instance _root_.WeilConjectures.CurveTrace.Twist.blocksComponentIntegral
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    IsIntegral (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme :=
  WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral (U.ι ≫ c) R s

local instance _root_.WeilConjectures.CurveTrace.Twist.blocksComponentNonempty
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    Nonempty (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme :=
  (WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral (U.ι ≫ c) R s).nonempty

local instance _root_.WeilConjectures.CurveTrace.Twist.blocksBoundaryFinite {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] :
    IsFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) :=
  WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_finite d j


structure _root_.WeilConjectures.CurveTrace.Twist.ComponentCompactification
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) where
  C : Scheme.{0}
  integral : IsIntegral C
  d : C ⟶ Spec (.of (AlgebraicClosure k))
  proper : IsProper d
  smooth : SmoothOfRelativeDimension 1 d
  j : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme ⟶ C
  openImm : IsOpenImmersion j
  hjd : j ≫ d = WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure (U.ι ≫ c) R s
  f : C ⟶ WeilConjectures.Etale.geom c
  finite : IsFinite f
  hfd : f ≫ WeilConjectures.Etale.geomToSpec c = d
  hjf : j ≫ f = WeilConjectures.CurveTrace.Twist.componentOpenToOpen c U R s ≫
    WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))

attribute [instance] WeilConjectures.CurveTrace.Twist.ComponentCompactification.integral WeilConjectures.CurveTrace.Twist.ComponentCompactification.proper
  WeilConjectures.CurveTrace.Twist.ComponentCompactification.smooth WeilConjectures.CurveTrace.Twist.ComponentCompactification.openImm WeilConjectures.CurveTrace.Twist.ComponentCompactification.finite


def _root_.WeilConjectures.CurveTrace.Twist.componentCompactification
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    WeilConjectures.CurveTrace.Twist.ComponentCompactification c U R s :=
  Classical.choice (by
    obtain ⟨C, d, j, f, h1, h2, h3, h4, h5, h6, h7, h8⟩ := WeilConjectures.CurveTrace.Twist.componentFiniteCompactification_exists c U R s
    exact ⟨⟨C, h1, d, h2, h3, j, h4, h5, f, h6, h7, h8⟩⟩)

variable (e : ℕ) (he : Nat.card k = p ^ e)

include he in
theorem _root_.WeilConjectures.CurveTrace.Twist.componentReturn_base (a : AddAut M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p a r) s = s) :
    (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p a r s hs).hom ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j ≫
        (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d =
      (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d ≫
        (WeilConjectures.CurveTrace.Twist.rootBaseAut (k := k) p e r).hom := by
  simpa only [← Category.assoc, (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).hjd] using
    WeilConjectures.CurveTrace.Twist.frameMixedComponent_rootBase (U.ι ≫ c) R p e he a r s hs


def _root_.WeilConjectures.CurveTrace.Twist.componentReturn (a : AddAut M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p a r) s = s) :
    Aut (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C :=
  WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
    (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j (WeilConjectures.CurveTrace.Twist.rootBaseAut (k := k) p e r)
    (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p a r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_base c U R p e he a r s hs)

theorem _root_.WeilConjectures.CurveTrace.Twist.componentReturn_open (a : AddAut M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p a r) s = s) :
    (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j ≫ (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he a r s hs).hom =
      (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p a r s hs).hom ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j :=
  WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut_open _ _ _ _ _

variable (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)

local instance _root_.WeilConjectures.CurveTrace.Twist.blocksLevelNeZero : NeZero (ℓ ^ (ν + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩


abbrev _root_.WeilConjectures.CurveTrace.Twist.componentCocone (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :=
  WeilConjectures.CurveTrace.constantOpenCocone (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j).subschemeι
    (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d (ℓ ^ (ν + 1))
    (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)

end WeilConjectures.CurveTrace.Twist

end


