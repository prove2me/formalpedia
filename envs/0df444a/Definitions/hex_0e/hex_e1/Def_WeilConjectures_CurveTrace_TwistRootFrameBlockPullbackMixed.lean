-- Prove2me | Definitions.hex_0e.hex_e1.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockPullbackMixed
-- name    : WeilConjectures_CurveTrace_TwistRootFrameBlockPullbackMixed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T15:57:21.240514+00:00
-- url     : https://prove2.me/theorems/0ee13f4b-b72b-52b9-8e7a-6b8cbcd3aa54
-- title:
--   Frame cover over a finite field: deck transformation then power of Frobenius on derived sections as a pullback map; blocks of pullback maps and inclusions of summands
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P$, and $G$ the group of additive automorphisms of $M$. Let $\tau$ be the automorphism `Etale.tauSigma p c` of $X_{\bar k}$, $\bar\jmath\colon U_{\bar k}\to X_{\bar k}$ the inclusion (`openInclusion`), $P'=P\times_UU_{\bar k}$ the geometric frame cover (`frameTotal`) with finite projection $q\colon P'\to U_{\bar k}$ (`frameProjection`), and $\Phi_U$, $\Phi_P$ the Frobenius automorphisms `frameOpenFrobenius` of $U_{\bar k}$ and `frameCoverFrobenius` of $P'$. Let $n$ be a natural number and $\mathcal S$ the sheaf `geometricFrameFiniteSupport c U R n`, that is $\bar\jmath_!q_*\underline{\mathbb Z/n}$.
--
--   - `Twist.frameTauAut`: the automorphism $\tau^{-1}$ of $X_{\bar k}$ (an abbreviation).
--   - `Twist.frameMixedCoefficient`: for $g\in G$ and $r$, the morphism $((\tau^{-1})^r)^*\mathcal S\to\mathcal S$ defined by recursion on $r$: for $r=0$, the isomorphism $(\mathrm{id})^*\mathcal S\cong\mathcal S$ followed by `frameDeckCoefficient c U R n g`; for $r+1$, the isomorphism for the pullback along a composite, the pullback by $\tau^{-1}$ of the morphism of rank $r$, and `frameFrobeniusCoefficient p c U R n`.
--   - `Twist.frameMixed_pullback`: `frameNativeDeck` of $g$ followed by the $r$-th power of `frameNativeFrobenius` equals `pullbackCoefficientOnDerived` for $(\tau^{-1})^r$ and `frameMixedCoefficient` of $(g,r)$.
--
--   Suppose $c$ proper, so that $P'$ has finitely many components, indexed by `Index`; `compSupport c U R n i` is the summand of $\mathcal S$ of index $i$, with inclusion `blockIn` and projection `blockOut`, and `nat c` sends a morphism of sheaves to the induced morphism on derived global sections.
--
--   - `Twist.frameBlockCoefficient`: for indices $i$, $l$, the morphism from $((\tau^{-1})^r)^*$ of `compSupport` of $i$ to `compSupport` of $l$ obtained from `frameMixedCoefficient` by `blockIn` and `blockOut` (an abbreviation).
--   - `Twist.nat_block_pullback`: for an isomorphism $f$ of $X_{\bar k}$ and a morphism $a\colon f^*\mathcal S\to\mathcal S$, the block of `pullbackCoefficientOnDerived f` $\mathcal S$ $a$ between the summands $i$ and $l$ is `pullbackCoefficientOnDerived` for $f$, `compSupport` of $i$ and the corresponding block of $a$.
--   - `Twist.constantSplit_ι`: the inclusion of the summand of index $i$ in the decomposition `constantCompactSupportNativeIso` is `nat c` of `blockIn`.
--   - `Twist.blockPbFrameNoetherian`: a local instance: $P'$ is Noetherian.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. `frameMixed_pullback` omits explicitly the properness of $c$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsProper c]` is not a hypothesis of `frameTauAut`, `frameMixedCoefficient`, `frameMixed_pullback`; `[CharP k p]` is not a hypothesis of `nat_block_pullback`, `constantSplit_ι`. The suffix `Mixed` records that this bundle is one part of a file cut into several bundles; the name is broader than the content.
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
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_b5.hex_dc.Def_WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_a9.hex_af.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientComposition
import Definitions.hex_a9.hex_28.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientNaturality
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_81.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrameNativeCoproduct
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_4f.hex_60.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement4
import Definitions.hex_e9.hex_c1.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockPullbackIdentity
import Definitions.hex_a2.hex_5e.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockSupport
import Definitions.hex_f7.hex_76.Def_WeilConjectures_CurveTrace_TwistRootFrameCoefficientDeck
import Definitions.hex_aa.hex_f4.Def_WeilConjectures_CurveTrace_TwistRootFrameCoefficientFrobenius
import Definitions.hex_55.hex_33.Def_WeilConjectures_CurveTrace_TwistRootFrameNativeBlocks
import Definitions.hex_95.hex_56.Def_WeilConjectures_CurveTrace_TwistRootFrameNativeOperatorWeighted
import Definitions.hex_5e.hex_96.Def_WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement4
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalFrameNativeCoproduct
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.perfectParallelComponentsCompactCohomologyIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blockSuppFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.nativeOpFrameNoetherian

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace


open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (Index nativeFunctor
  constantCompactSupportNativeIso frameComponentNative)

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [IsProper c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (n : ℕ) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance _root_.WeilConjectures.CurveTrace.Twist.blockPbFrameNoetherian : IsNoetherian (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) :=
  WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameTotal_noetherian c U R


abbrev _root_.WeilConjectures.CurveTrace.Twist.frameTauAut : Aut (WeilConjectures.Etale.geom c) := asIso (inv (WeilConjectures.Etale.tauSigma p c))


def _root_.WeilConjectures.CurveTrace.Twist.frameMixedCoefficient (g : WeilConjectures.CurveTrace.FrameCover.Group M) : (r : ℕ) →
    ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom).obj (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) ⟶
      WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n)
  | 0 => (FiniteFields.Etale.smallEtalePullbackId (WeilConjectures.Etale.geom c)).hom.app _ ≫ WeilConjectures.CurveTrace.Twist.frameDeckCoefficient c U R n g
  | r + 1 => (FiniteFields.Etale.smallEtalePullbackComp (WeilConjectures.CurveTrace.Twist.frameTauAut c p).hom (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom).hom.app _ ≫
      (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Twist.frameTauAut c p).hom).map (WeilConjectures.CurveTrace.Twist.frameMixedCoefficient g r) ≫
      WeilConjectures.CurveTrace.Twist.frameFrobeniusCoefficient p c U R n

omit [IsProper c] in

theorem _root_.WeilConjectures.CurveTrace.Twist.frameMixed_pullback (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Twist.frameNativeDeck c U R n g ≫ WeilConjectures.CurveTrace.Twist.frameNativeFrobenius c U R n p ^ r) =
      DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) (WeilConjectures.CurveTrace.Twist.frameMixedCoefficient c U R n p g r)) := by
  induction r with
  | zero =>
    rw [pow_zero, End.one_def, Category.comp_id]
    exact (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_id_comp _ (WeilConjectures.CurveTrace.Twist.frameDeckCoefficient c U R n g)).symm
  | succ r ih =>
    rw [pow_succ', End.mul_def, ← Category.assoc, CategoryTheory.Functor.map_comp, ih]
    exact WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_trans (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom (WeilConjectures.CurveTrace.Twist.frameTauAut c p).hom
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) (WeilConjectures.CurveTrace.Twist.frameMixedCoefficient c U R n p g r)
      (WeilConjectures.CurveTrace.Twist.frameFrobeniusCoefficient p c U R n)


abbrev _root_.WeilConjectures.CurveTrace.Twist.frameBlockCoefficient (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) (i l : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom).obj (WeilConjectures.CurveTrace.Twist.compSupport c U R n i) ⟶ WeilConjectures.CurveTrace.Twist.compSupport c U R n l :=
  (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom).map (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) ≫
    WeilConjectures.CurveTrace.Twist.frameMixedCoefficient c U R n p g r ≫ WeilConjectures.CurveTrace.Twist.blockOut c U R n l


theorem _root_.WeilConjectures.CurveTrace.Twist.nat_block_pullback (f : WeilConjectures.Etale.geom c ⟶ WeilConjectures.Etale.geom c) [IsIso f]
    (a : (FiniteFields.Etale.smallEtalePullback f).obj (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) ⟶
      WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) (i l : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    WeilConjectures.CurveTrace.Twist.nat c (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) ≫ DerivedCategory.Plus.ι.map
        (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) a) ≫
      WeilConjectures.CurveTrace.Twist.nat c (WeilConjectures.CurveTrace.Twist.blockOut c U R n l) =
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f (WeilConjectures.CurveTrace.Twist.compSupport c U R n i)
      ((FiniteFields.Etale.smallEtalePullback f).map (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) ≫ a ≫ WeilConjectures.CurveTrace.Twist.blockOut c U R n l)) := by
  have hn := WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_naturality f (WeilConjectures.CurveTrace.Twist.blockIn c U R n i)
    (𝟙 (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n)) ((FiniteFields.Etale.smallEtalePullback f).map (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) ≫ a) a
    (by rw [Category.comp_id])
  have hid : DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap (WeilConjectures.Etale.geom c)
        (𝟙 (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n))))) = 𝟙 _ :=
    (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.nativeFunctor (WeilConjectures.Etale.geom c)).map_id _
  rw [hid, Category.comp_id] at hn
  have h1 : WeilConjectures.CurveTrace.Twist.nat c (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) ≫ DerivedCategory.Plus.ι.map
      (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f (WeilConjectures.CurveTrace.ParallelComponents.Comparison.geometricFrameFiniteSupport c U R n) a) =
      DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f (WeilConjectures.CurveTrace.Twist.compSupport c U R n i)
        ((FiniteFields.Etale.smallEtalePullback f).map (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) ≫ a)) := hn
  have hc := WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_comp f (WeilConjectures.CurveTrace.Twist.compSupport c U R n i)
    ((FiniteFields.Etale.smallEtalePullback f).map (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) ≫ a) (WeilConjectures.CurveTrace.Twist.blockOut c U R n l)
  have hπ : WeilConjectures.CurveTrace.Twist.nat c (WeilConjectures.CurveTrace.Twist.blockOut c U R n l) = DerivedCategory.Plus.ι.map
      (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map (DerivedCategory.Plus.Q.map
        (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap (WeilConjectures.Etale.geom c) (WeilConjectures.CurveTrace.Twist.blockOut c U R n l)))) := rfl
  rw [← Category.assoc, h1, hπ, ← DerivedCategory.Plus.ι.map_comp, hc, Category.assoc]

theorem _root_.WeilConjectures.CurveTrace.Twist.constantSplit_ι (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    biproduct.ι (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameComponentNative c U R n) i ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.constantCompactSupportNativeIso (WeilConjectures.Etale.geom c) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)).inv =
      WeilConjectures.CurveTrace.Twist.nat c (WeilConjectures.CurveTrace.Twist.blockIn c U R n i) := by
  simp [WeilConjectures.CurveTrace.ParallelComponents.Coproduct.constantCompactSupportNativeIso, WeilConjectures.CurveTrace.Twist.blockIn]

end WeilConjectures.CurveTrace.Twist

end


