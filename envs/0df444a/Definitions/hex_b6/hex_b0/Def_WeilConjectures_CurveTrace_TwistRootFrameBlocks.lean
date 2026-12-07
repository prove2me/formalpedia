-- Prove2me | Definitions.hex_b6.hex_b0.Def_WeilConjectures_CurveTrace_TwistRootFrameBlocks
-- name    : WeilConjectures_CurveTrace_TwistRootFrameBlocks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T17:51:57.210015+00:00
-- url     : https://prove2.me/theorems/b6b04238-2704-5f41-8233-9363706dd086
-- title:
--   Frame cover of an open of a curve over a finite field, under the hypotheses stated below: maps between the cohomology of the open complex of a component and that of the weighted complex
-- statement:
--   First part. Let $n$ be a natural number.
--
--   - `Twist.moduleDerivedHomologyIso`: for a complex $K$ (indexed by $\mathbb Z$) of $\mathbb Z/n$-modules and an integer $q$, the isomorphism between the abelian group underlying $H^q(K)$ and the degree-$q$ cohomology, in the derived category of abelian groups, of the class of the complex underlying $K$.
--   - `Twist.zmodLinear`: a morphism between the abelian groups underlying two $\mathbb Z/n$-modules, as a $\mathbb Z/n$-linear map.
--
--   Second part. Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a proper morphism of schemes, smooth of relative dimension $1$ and geometrically integral, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P$, and $G$ the group of additive automorphisms of $M$. Let $\tau$ be the automorphism `Etale.tauSigma p c` of $X_{\bar k}$, $\bar\jmath\colon U_{\bar k}\to X_{\bar k}$ the inclusion, $P'=P\times_UU_{\bar k}$ the geometric frame cover (`frameTotal`), and suppose `Nat.card k = p ^ e`. For $g\in G$ and a natural number $r$, `frameMixedAut` is the automorphism of the base change of $P$ to $\bar k$ given by the deck transformation of $g$ composed with the $r$-th power of Frobenius; $s$ denotes a connected component, $P_s$ its open subscheme, $(C,d,j,f)$ its chosen compactification `componentCompactification c U R s`, and, when $s$ is fixed by the induced permutation (hypothesis `hs`), `frameMixedComponentAut` is the restriction to $P_s$ and `componentReturn` the automorphism of $C$ extending it. Let $\ell\ne p$ be a prime, $\nu$ a natural number and $N=\ell^{\nu+1}$, assumed nonzero in $k$; `componentCocone c U R p ℓ ν hℓp s` is the open complex of the compactification of $s$ with coefficients $\mathbb Z/N$, `frameWeightedComplex c U R N hm` the complex of $\mathbb Z/N$-modules underlying the perfect complex, and `descendedPerfectComponentNativeIso` the decomposition of its class as a direct sum of the objects `frameComponentNative`.
--
--   - `Twist.frameBlockIso`: for $g\in G$, $r$ and a component $s$, an isomorphism chosen from `frameBlock_cocone`, between `frameComponentNative` at the index of $s$ and the class of the complex underlying `componentCocone`.
--   - `Twist.blockInj`: for an integer $q$, the morphism of abelian groups from $H^q$ of `componentCocone` to $H^q$ of `frameWeightedComplex` induced on cohomology by the inverse of `frameBlockIso`, the inclusion of the summand of index of $s$ and the inverse of `descendedPerfectComponentNativeIso`.
--   - `Twist.blockProj`: the morphism of abelian groups from $H^q$ of `frameWeightedComplex` to $H^q$ of `componentCocone` induced by `descendedPerfectComponentNativeIso`, the projection onto the summand of index of $s$ and `frameBlockIso`.
--   - `Twist.frameBlocksQuasiCompact`, `frameBlocksSmooth`, `frameBlocksNoetherian`, `frameBlocksComponentNonempty`, `frameBlocksBoundaryFinite`, `frameBlocksOpenFinite`, `frameBlocksOpenProjective`, `frameBlocksLevelNeZero`: eight local instances (quasi-compactness and smoothness of $U$ over $k$, Noetherianity of the base change of $P$, nonemptiness of $P_s$, finiteness of the boundary and finite projective terms of `constantOpenCocone` for a nonempty open of a smooth proper integral curve over $\bar k$, and $N\ne0$).
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. The two definitions of the first part carry none of the hypotheses of the second part, which the file omits explicitly for the first. The type of `frameBlockIso` is not written in the file. The file states no property of `blockInj` and `blockProj`.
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
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_b5.hex_dc.Def_WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_81.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrameNativeCoproduct
import Definitions.hex_fe.hex_39.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameNativeWeighted
import Definitions.hex_98.hex_f6.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_e0.hex_85.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionCone
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_8d.hex_de.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedFinite
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
import Definitions.hex_09.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootComponentPiece
import Definitions.hex_b1.hex_89.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockSquare
import Definitions.hex_55.hex_33.Def_WeilConjectures_CurveTrace_TwistRootFrameNativeBlocks
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalFrameNativeCoproduct
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.perfectParallelComponentsCompactCohomologyIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.perfectParallelComponentsCurvesIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeFiniteBoundary
attribute [local instance] WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blockSquareComponentNonempty
attribute [local instance] WeilConjectures.CurveTrace.Twist.blockSquareQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.squareLevelNeZero

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.Trace.FinalMixedTrace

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

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksQuasiCompact : QuasiCompact (U.ι ≫ c) := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian c
  infer_instance

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksSmooth : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
  smoothOfRelativeDimension_comp (n := 0) (m := 1) U.ι c

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksNoetherian : IsNoetherian (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.geometricFrameNoetherian (U.ι ≫ c) R

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksComponentNonempty
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    Nonempty (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme :=
  (WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral (U.ι ≫ c) R s).nonempty

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksBoundaryFinite {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] :
    IsFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) :=
  WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_finite d j

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksOpenFinite {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] (n : ℕ) [NeZero n]
    (hn : (n : AlgebraicClosure k) ≠ 0) (A : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) A]
    [Module.Projective (ZMod n) A] (q : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.constantOpenCocone (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn A).X q) :=
  WeilConjectures.CurveTrace.constantOpenCocone_finite _ d _ _ _ q

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksOpenProjective {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] (n : ℕ) [NeZero n]
    (hn : (n : AlgebraicClosure k) ≠ 0) (A : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) A]
    [Module.Projective (ZMod n) A] (q : ℤ) :
    Module.Projective (ZMod n)
      ((WeilConjectures.CurveTrace.constantOpenCocone (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn A).X q) :=
  WeilConjectures.CurveTrace.constantOpenCocone_projective _ d _ _ _ q

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (frameComponentNative
  descendedPerfectComponentNativeIso Index enumeration)

variable (e : ℕ) (he : Nat.card k = p ^ e) (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)

local instance _root_.WeilConjectures.CurveTrace.Twist.frameBlocksLevelNeZero : NeZero (ℓ ^ (ν + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

omit [Finite k] [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c] [Fact p.Prime]
  [CharP k p] in

def _root_.WeilConjectures.CurveTrace.Twist.moduleDerivedHomologyIso {n : ℕ} (K : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ) (q : ℤ) :
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).obj (K.homology q) ≅
      (DerivedCategory.homologyFunctor Ab.{1} q).obj (DerivedCategory.Q.obj
        (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
  ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors Ab.{1} q).app
      (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm


def _root_.WeilConjectures.CurveTrace.Twist.zmodLinear {n : ℕ} {P Q : ModuleCat.{1} (ZMod n)}
    (f : (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).obj P ⟶
      (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).obj Q) : P →ₗ[ZMod n] Q :=
  let f' : (P : Type 1) →+ (Q : Type 1) := f.hom
  { f' with map_smul' := ZMod.map_smul f' }


def _root_.WeilConjectures.CurveTrace.Twist.frameBlockIso (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :=
  (WeilConjectures.CurveTrace.Twist.frameBlock_cocone c U R p s e he ℓ ν hℓp hm g r).choose


def _root_.WeilConjectures.CurveTrace.Twist.blockInj (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) (q : ℤ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).obj
        ((WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q) ⟶
      (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).obj
        ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q) :=
  (WeilConjectures.CurveTrace.Twist.moduleDerivedHomologyIso (WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s) q).hom ≫
    (DerivedCategory.homologyFunctor Ab.{1} q).map
      ((WeilConjectures.CurveTrace.Twist.frameBlockIso c U R p e he ℓ ν hℓp hm g r s).inv ≫
        biproduct.ι (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameComponentNative c U R (ℓ ^ (ν + 1))) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.descendedPerfectComponentNativeIso c U R (ℓ ^ (ν + 1)) hm).inv) ≫
    (WeilConjectures.CurveTrace.Twist.moduleDerivedHomologyIso (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm) q).inv


def _root_.WeilConjectures.CurveTrace.Twist.blockProj (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) (q : ℤ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).obj
        ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q) ⟶
      (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).obj
        ((WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q) :=
  (WeilConjectures.CurveTrace.Twist.moduleDerivedHomologyIso (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm) q).hom ≫
    (DerivedCategory.homologyFunctor Ab.{1} q).map
      ((WeilConjectures.CurveTrace.ParallelComponents.Coproduct.descendedPerfectComponentNativeIso c U R (ℓ ^ (ν + 1)) hm).hom ≫
        biproduct.π (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameComponentNative c U R (ℓ ^ (ν + 1))) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫
        (WeilConjectures.CurveTrace.Twist.frameBlockIso c U R p e he ℓ ν hℓp hm g r s).hom) ≫
    (WeilConjectures.CurveTrace.Twist.moduleDerivedHomologyIso (WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s) q).inv

end WeilConjectures.CurveTrace.Twist

end


