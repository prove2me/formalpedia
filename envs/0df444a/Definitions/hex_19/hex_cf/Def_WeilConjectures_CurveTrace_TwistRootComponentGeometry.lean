-- Prove2me | Definitions.hex_19.hex_cf.Def_WeilConjectures_CurveTrace_TwistRootComponentGeometry
-- name    : WeilConjectures_CurveTrace_TwistRootComponentGeometry
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T17:15:44.383587+00:00
-- url     : https://prove2.me/theorems/19cf77e0-420a-5280-a139-48737dd58e1c
-- title:
--   Frame cover of an open of a curve over a finite field, under the hypotheses stated below: the automorphism of a piece of the geometric cover given by deck and Frobenius, and its compatibilities
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a proper morphism of schemes, smooth of relative dimension $1$ and geometrically integral, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P$, and $G$ the group of additive automorphisms of $M$. Let $\tau$ be the automorphism `Etale.tauSigma p c` of $X_{\bar k}$, $\bar\jmath\colon U_{\bar k}\to X_{\bar k}$ the inclusion, $P'=P\times_UU_{\bar k}$ the geometric frame cover (`frameTotal`), and suppose `Nat.card k = p ^ e`. For $g\in G$ and a natural number $r$, `frameMixedAut` is the automorphism of the base change of $P$ to $\bar k$ given by the deck transformation of $g$ composed with the $r$-th power of Frobenius; $s$ denotes a connected component, $P_s$ its open subscheme, $(C,d,j,f)$ its chosen compactification `componentCompactification c U R s`, and, when $s$ is fixed by the induced permutation (hypothesis `hs`), `frameMixedComponentAut` is the restriction to $P_s$ and `componentReturn` the automorphism of $C$ extending it. The piece of $P'$ of index `componentIndex c U R s` is identified with $P_s$ by `pieceComponentIso`, and maps to $C$ by `pieceToCompact`.
--
--   - `Twist.mixF_eq`: for $g\in G$ and $r$, the endomorphism `mixF c U R p g r` of $P'$ is the morphism of the automorphism `frameCoverDeck` of $g$ composed with the $r$-th power of `frameCoverFrobenius`.
--   - `Twist.blockOut_eq`: for a natural number $n$ and an index $i$, the projection `blockOut c U R n i` is $\bar\jmath_!$ of the morphism `GaloisPush.compOut` for the inclusion of the piece of index $i$ and the projection $P'\to U_{\bar k}$, with coefficients $\mathbb Z/n$.
--   - `Twist.pieceAut`: for $g$, $r$ and a component $s$ fixed as above, the automorphism of the piece obtained by conjugating `frameMixedComponentAut` by `pieceComponentIso`.
--   - `Twist.piece_mixed`: `pieceAut` followed by the inclusion of the piece into $P'$ equals that inclusion followed by `mixF c U R p g r`.
--   - `Twist.piece_return`: `pieceAut` followed by `pieceToCompact` equals `pieceToCompact` followed by `componentReturn`.
--   - `Twist.compact_tau`: `componentReturn` followed by $f\colon C\to X_{\bar k}$ equals $f$ followed by $(\tau^{-1})^r$ (`frameTauAut c p ^ r`).
--   - `Twist.geomQuasiCompact`, `geomNoetherian`, `geomFrameNoetherian`, `geomFrameFinite`: four local instances (quasi-compactness of $U$ over $k$, Noetherianity of the base change of $P$ and of $P'$, finiteness of $P'\to U_{\bar k}$).
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. `mixF_eq` omits explicitly the hypotheses on $c$ and the finiteness of $M$; `blockOut_eq` omits smoothness and geometric integrality; the cardinality hypothesis is included explicitly in `piece_mixed`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `mixF_eq`, `blockOut_eq`, `pieceAut`, `piece_mixed`; `[IsProper c]` is not a hypothesis of `mixF_eq`; `[GeometricallyIntegral c]` is not a hypothesis of `mixF_eq`, `blockOut_eq`, `pieceAut`, `piece_mixed`; `[Finite M]` is not a hypothesis of `mixF_eq`; `[CharP k p]` is not a hypothesis of `blockOut_eq`; `(he : Nat.card k = p ^ e)` is not a hypothesis of `pieceAut`.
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
import Definitions.hex_7c.hex_09.Def_WeilConjectures_CurveTrace_ConstantBaseChangeComplement
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_ec.hex_89.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsCompactCohomology
import Definitions.hex_0b.hex_66.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsCompactModels
import Definitions.hex_b4.hex_6c.Def_WeilConjectures_CurveTrace_TraceCurveFinalTwistCoverMixed
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_70.hex_84.Def_WeilConjectures_CurveTrace_TwistRootComponentCoconeIso
import Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
import Definitions.hex_09.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootComponentPiece
import Definitions.hex_a4.hex_ce.Def_WeilConjectures_CurveTrace_TwistRootComponentTransportK
import Definitions.hex_0b.hex_4e.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockCocone
import Definitions.hex_0e.hex_e1.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockPullbackMixed
import Definitions.hex_a2.hex_5e.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockSupport
import Definitions.hex_50.hex_cf.Def_WeilConjectures_CurveTrace_TwistRootFrameMixedClosed
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blockSuppFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceGeomNoetherian

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (inclusion componentToOpen Index piece)

open WeilConjectures.CurveTrace.ConstantBaseChange

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

local instance _root_.WeilConjectures.CurveTrace.Twist.geomQuasiCompact : QuasiCompact (U.ι ≫ c) := by
  have := LocallyOfFiniteType.isLocallyNoetherian c
  infer_instance

local instance _root_.WeilConjectures.CurveTrace.Twist.geomNoetherian : IsNoetherian (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.geometricFrameNoetherian (U.ι ≫ c) R

local instance _root_.WeilConjectures.CurveTrace.Twist.geomFrameNoetherian : IsNoetherian (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) :=
  WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameTotal_noetherian c U R

local instance _root_.WeilConjectures.CurveTrace.Twist.geomFrameFinite : IsFinite (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) := by
  have : IsFinite R.P.hom := R.finite_projection
  infer_instance

omit [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c] [Finite M] in

theorem _root_.WeilConjectures.CurveTrace.Twist.mixF_eq (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) :
    WeilConjectures.CurveTrace.Twist.mixF c U R p g r = (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd * WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom := by
  induction r with
  | zero => exact (Category.id_comp _).symm
  | succ r ih =>
    change (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom ≫ WeilConjectures.CurveTrace.Twist.mixF c U R p g r = _
    rw [ih]
    change _ = ((WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom) ≫ _
    rw [Category.assoc]
    rfl

omit [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] in

theorem _root_.WeilConjectures.CurveTrace.Twist.blockOut_eq (n : ℕ) (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    WeilConjectures.CurveTrace.Twist.blockOut c U R n i = (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
      (WeilConjectures.CurveTrace.GaloisPush.compOut (ι := WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i) (π := WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)
        (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) := by
  have hP := WeilConjectures.CurveTrace.ParallelComponents.Coproduct.compactSupportSheafIso_projection (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) i
  have nC := (FiniteFields.Etale.smallEtalePushforwardComp (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).hom.naturality
    (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.restrictedConstantIso (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n) i).hom
  have hu := WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_pullback (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i) (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))
  simp only [Functor.comp_map] at nC
  simp only [WeilConjectures.CurveTrace.Twist.blockOut, WeilConjectures.CurveTrace.Twist.frameSplit, WeilConjectures.CurveTrace.ParallelComponents.Coproduct.constantCompactSupportSheafIso, Iso.trans_hom, biproduct.mapIso_hom,
    Category.assoc, biproduct.map_π]
  rw [reassoc_of% hP]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentSupportIso, Functor.mapIso_hom, Iso.app_hom, Functor.mapIso_hom,
    ← CategoryTheory.Functor.map_comp]
  congr 1
  have hu' := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).map z) hu
  simp only [CategoryTheory.Functor.map_comp] at hu'
  rw [← nC, WeilConjectures.CurveTrace.GaloisPush.compOut, WeilConjectures.CurveTrace.ConstantBaseChange.can, WeilConjectures.CurveTrace.ParallelComponents.Coproduct.restrictedConstantIso, Iso.trans_hom, Iso.app_hom]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% hu']

variable (e : ℕ) (he : Nat.card k = p ^ e)


def _root_.WeilConjectures.CurveTrace.Twist.pieceAut (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    Aut (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)).toScheme :=
  WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s ≪≫ WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs ≪≫
    (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).symm

omit [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] in
include he in
theorem _root_.WeilConjectures.CurveTrace.Twist.piece_mixed (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    (WeilConjectures.CurveTrace.Twist.pieceAut c U R p g r s hs).hom ≫ WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) =
      WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ WeilConjectures.CurveTrace.Twist.mixF c U R p g r := by
  have hι : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) =
      (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).inv := by
    rw [← Category.assoc, WeilConjectures.CurveTrace.Twist.pieceComponentIso_fac, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hmix := WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_mixed c U R p e he g r
  have hmix' : (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).inv ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd * WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom =
      (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck (U.ι ≫ c) R g.toAdd * WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius (U.ι ≫ c) R p ^ r).hom ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hmix, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [WeilConjectures.CurveTrace.Twist.mixF_eq, hι]
  simp only [WeilConjectures.CurveTrace.Twist.pieceAut, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut_inclusion (U.ι ≫ c) R p g.toAdd r s hs), hmix']

theorem _root_.WeilConjectures.CurveTrace.Twist.piece_return (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    (WeilConjectures.CurveTrace.Twist.pieceAut c U R p g r s hs).hom ≫ WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s =
      WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s ≫ (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs).hom := by
  simp only [WeilConjectures.CurveTrace.Twist.pieceAut, WeilConjectures.CurveTrace.Twist.pieceToCompact, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [WeilConjectures.CurveTrace.Twist.componentReturn_open]

theorem _root_.WeilConjectures.CurveTrace.Twist.compact_tau (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs).hom ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f =
      (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f ≫ (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom := by
  have h₁ : (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom = (End.of (inv (WeilConjectures.Etale.tauSigma p c))) ^ r :=
    (Aut.toEnd (WeilConjectures.Etale.geom c)).map_pow _ r
  rw [h₁]
  exact WeilConjectures.CurveTrace.Twist.componentReturn_over c U R p e he g r s hs

end WeilConjectures.CurveTrace.Twist

end


