-- Prove2me | Definitions.hex_b1.hex_89.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockSquare
-- name    : WeilConjectures_CurveTrace_TwistRootFrameBlockSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T17:50:30.184241+00:00
-- url     : https://prove2.me/theorems/b1894b6f-e5e9-5928-b999-8275a2b29afe
-- title:
--   Frame cover of an open of a curve over a finite field, under the hypotheses stated below: the diagonal block of a component and the open complex of its compactification, with their operators
-- statement:
--   First part. Sheaves are abelian sheaves on small étale sites.
--
--   - `Twist.isIso_restr_congr`: for equal étale morphisms $j_1=j_2$ and a morphism $\varphi$ of sheaves, if the restriction of $\varphi$ along $j_1$ is an isomorphism, so is its restriction along $j_2$.
--   - `Twist.isIso_shriek_counit_of_iso`: for an open immersion $j\colon O\to Z$ and a sheaf $N$ on $Z$ isomorphic to $j_!L$ for some sheaf $L$ on $O$, the counit of the adjunction between $j_!$ and restriction is an isomorphism at $N$.
--
--   Second part. Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a proper morphism of schemes, smooth of relative dimension $1$ and geometrically integral, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P$, and $G$ the group of additive automorphisms of $M$. Let $\tau$ be the automorphism `Etale.tauSigma p c` of $X_{\bar k}$, $\bar\jmath\colon U_{\bar k}\to X_{\bar k}$ the inclusion, $P'=P\times_UU_{\bar k}$ the geometric frame cover (`frameTotal`), and suppose `Nat.card k = p ^ e`. For $g\in G$ and a natural number $r$, `frameMixedAut` is the automorphism of the base change of $P$ to $\bar k$ given by the deck transformation of $g$ composed with the $r$-th power of Frobenius; $s$ denotes a connected component, $P_s$ its open subscheme, $(C,d,j,f)$ its chosen compactification `componentCompactification c U R s`, and, when $s$ is fixed by the induced permutation (hypothesis `hs`), `frameMixedComponentAut` is the restriction to $P_s$ and `componentReturn` the automorphism of $C$ extending it. Let $\ell\ne p$ be a prime, $\nu$ a natural number, $N=\ell^{\nu+1}$ and $\Lambda=\mathbb Z/N$; `componentBoundary` is the inclusion into $C$ of the reduced complement of $P_s$, and `componentCocone` the complex `constantOpenCocone` for it, $d$ and $\Lambda$.
--
--   - `Twist.compSupp`: the sheaf on $C$ obtained by extending by zero the restriction of $\underline\Lambda_C$ to the open complement of the boundary (an abbreviation); `Twist.compSuppCounit`: the first morphism of the excision complex, from `compSupp` to $\underline\Lambda_C$ (an abbreviation).
--   - `Twist.compSuppCounit_restr_isIso`: the restriction of `compSuppCounit` along `pieceToCompact` is an isomorphism. Registered as an instance.
--   - `Twist.componentSupportMap`: the morphism from $\bar\jmath_!$ of the pushforward to $U_{\bar k}$ of $\underline\Lambda$ on the piece, to $f_*$ of `compSupp`, adjunct of the composite of the pushforward of `GaloisPush.supportPhi` and of the inverse of `restrCartesianPushforwardIso` of the square `pieceToCompact_isPullback`.
--   - `Twist.componentSupportMap_transpose`: the adjunct of `componentSupportMap` is that composite.
--   - `Twist.supportPhi_isIso`, `Twist.componentSupportMap_isIso`: `supportPhi` for `compSuppCounit`, and `componentSupportMap`, are isomorphisms. Registered as instances.
--   - `Twist.frameBlock_coefficient_square`: for $g\in G$, $r$ and $s$ fixed (hypothesis `hs`), `frameBlockCoefficient` of the index of $s$ at level $N$ followed by `componentSupportMap` equals the pullback by $(\tau^{-1})^r$ of `componentSupportMap`, followed by the base change map of the square formed by `componentReturn`, $f$ and $(\tau^{-1})^r$ at `compSupp`, and by $f_*$ of `returnSupportCoefficient` for $j$, `frameMixedComponentAut` and `componentReturn`.
--   - `Twist.componentSupportIso`: the isomorphism between `frameComponentNative c U R N` at the index of $s$ and the derived global sections of `compSupp` (`derivedObject`), composed of the image of `componentSupportMap` on derived sections and of `finitePushNativeIso f`.
--   - `Twist.frameBlock_component_square`: if $N$ is nonzero in $k$ and $s$ is fixed, `frameBlock c U R p ℓ ν hm g r` at the index of $s$ followed by `componentSupportIso` equals `componentSupportIso` followed by `Godement.pullbackCoefficientOnDerived` for `componentReturn`, `compSupp` and `returnSupportCoefficient`.
--   - `Twist.componentCoconeIsoSq`: the isomorphism between `frameComponentNative` at the index of $s$ and the class of the complex of abelian groups underlying `componentCocone`, composed of `componentSupportIso` and `constantOpenCoconeNativeIso`.
--   - `Twist.frameBlock_cocone_square`: under the same hypotheses, `frameBlock` followed by `componentCoconeIsoSq` equals `componentCoconeIsoSq` followed by the class of the morphism underlying `returnOpenCoconeAction` for $d$, $j$, `frameMixedComponentAut` and `componentReturn`.
--   - `Twist.frameBlock_cocone`: if $N$ is nonzero in $k$, for $g\in G$ and $r$ there is an isomorphism $\psi$ between `frameComponentNative` at the index of $s$ and the class of the complex underlying `componentCocone` such that, whenever $s$ is fixed by the permutation induced by `frameMixedAut` of $(g,r)$, `frameBlock` followed by $\psi$ equals $\psi$ followed by the class of the morphism underlying that `returnOpenCoconeAction`.
--   - `Twist.blockSquareQuasiCompact`, `blockSquareSmooth`, `blockSquareNoetherian`, `blockSquareComponentNonempty`, `blockSquareBoundaryFinite`, `squareLevelNeZero`: six local instances (quasi-compactness and smoothness of $U$ over $k$, Noetherianity of the base change of $P$, nonemptiness of $P_s$, finiteness over $\bar k$ of the reduced complement of a nonempty open of a smooth proper integral curve, and $N\ne0$).
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. `componentSupportMap_transpose` omits explicitly the primality of $\ell$; the cardinality hypothesis is included explicitly in `frameBlock_coefficient_square`. The isomorphism of `frameBlock_cocone` does not depend on `hs`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[CharP k p]` is not a hypothesis of `compSupp`, `compSuppCounit`, `compSuppCounit_restr_isIso`, `componentSupportMap`, `componentSupportMap_transpose`, `supportPhi_isIso`, `componentSupportMap_isIso`, `componentSupportIso`; `(he : Nat.card k = p ^ e)` is not a hypothesis of `compSupp`, `compSuppCounit`, `compSuppCounit_restr_isIso`, `componentSupportMap`, `componentSupportMap_transpose`, `supportPhi_isIso`, `componentSupportMap_isIso`, `componentSupportIso`, `componentCoconeIsoSq`; `(hℓp : ℓ ≠ p)` is not a hypothesis of `frameBlock_coefficient_square`, `frameBlock_component_square`.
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_73.hex_54.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy3
import Definitions.hex_5e.hex_b8.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSemilinear
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_b5.hex_dc.Def_WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_8b.hex_c5.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCoconeConsumer
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_0b.hex_66.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsCompactModels
import Definitions.hex_81.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrameNativeCoproduct
import Definitions.hex_fe.hex_39.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameNativeWeighted
import Definitions.hex_98.hex_f6.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_e0.hex_85.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionCone
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_8d.hex_de.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedFinite
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_47.hex_55.Def_WeilConjectures_CurveTrace_TwistRootCoconeReturnNative
import Definitions.hex_70.hex_84.Def_WeilConjectures_CurveTrace_TwistRootComponentCoconeIso
import Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
import Definitions.hex_19.hex_cf.Def_WeilConjectures_CurveTrace_TwistRootComponentGeometry
import Definitions.hex_09.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootComponentPiece
import Definitions.hex_70.hex_60.Def_WeilConjectures_CurveTrace_TwistRootComponentTransport
import Definitions.hex_a4.hex_ce.Def_WeilConjectures_CurveTrace_TwistRootComponentTransportK
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_4f.hex_60.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement4
import Definitions.hex_47.hex_28.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockPullbackSplit
import Definitions.hex_a2.hex_5e.Def_WeilConjectures_CurveTrace_TwistRootFrameBlockSupport
import Definitions.hex_50.hex_cf.Def_WeilConjectures_CurveTrace_TwistRootFrameMixedClosed
import Definitions.hex_55.hex_33.Def_WeilConjectures_CurveTrace_TwistRootFrameNativeBlocks
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoB
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalCompactModels
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.perfectParallelComponentsCurvesIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeFiniteBoundary
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.geomFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceGeomNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.returnNativeBoundaryFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.returnNativeIso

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

open WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (inclusion componentToOpen)

open WeilConjectures.CurveTrace.ParallelComponents.Pasting

open WeilConjectures.CurveTrace.ConstantBaseChange

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

theorem _root_.WeilConjectures.CurveTrace.Twist.isIso_restr_congr {Y C : Scheme.{0}} {j₁ j₂ : Y ⟶ C} [Etale j₁] [Etale j₂] (e : j₁ = j₂)
    {F G : FiniteFields.Etale.SmallEtaleAbelianSheaf C} (φ : F ⟶ G) (h : IsIso ((WeilConjectures.Etale.restr j₁).map φ)) : IsIso ((WeilConjectures.Etale.restr j₂).map φ) := by
  subst e
  exact h


theorem _root_.WeilConjectures.CurveTrace.Twist.isIso_shriek_counit_of_iso {O Z : Scheme.{0}} (j : O ⟶ Z) [IsOpenImmersion j]
    {L : FiniteFields.Etale.SmallEtaleAbelianSheaf O} {N : FiniteFields.Etale.SmallEtaleAbelianSheaf Z} (e : (WeilConjectures.Etale.shriek j).obj L ≅ N) :
    IsIso ((WeilConjectures.Etale.shriekAdj j).counit.app N) := by
  have h₀ : IsIso ((WeilConjectures.Etale.shriekAdj j).counit.app ((WeilConjectures.Etale.shriek j).obj L)) := by
    have t := (WeilConjectures.Etale.shriekAdj j).left_triangle_components L
    have : IsIso ((WeilConjectures.Etale.shriek j).map ((WeilConjectures.Etale.shriekAdj j).unit.app L) ≫ (WeilConjectures.Etale.shriekAdj j).counit.app ((WeilConjectures.Etale.shriek j).obj L)) := by
      rw [t]; exact IsIso.id _
    exact IsIso.of_isIso_comp_left ((WeilConjectures.Etale.shriek j).map ((WeilConjectures.Etale.shriekAdj j).unit.app L)) _
  have n := (WeilConjectures.Etale.shriekAdj j).counit.naturality e.hom
  simp only [Functor.comp_map, Functor.id_map] at n
  have : IsIso ((WeilConjectures.Etale.shriek j).map ((WeilConjectures.Etale.restr j).map e.hom) ≫ (WeilConjectures.Etale.shriekAdj j).counit.app N) := by
    rw [n]; infer_instance
  exact IsIso.of_isIso_comp_left ((WeilConjectures.Etale.shriek j).map ((WeilConjectures.Etale.restr j).map e.hom)) _

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
  WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
  WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective

local instance _root_.WeilConjectures.CurveTrace.Twist.blockSquareQuasiCompact : QuasiCompact (U.ι ≫ c) := by
  have := LocallyOfFiniteType.isLocallyNoetherian c
  infer_instance

local instance _root_.WeilConjectures.CurveTrace.Twist.blockSquareSmooth : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
  smoothOfRelativeDimension_comp (n := 0) (m := 1) U.ι c

local instance _root_.WeilConjectures.CurveTrace.Twist.blockSquareNoetherian : IsNoetherian (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.geometricFrameNoetherian (U.ι ≫ c) R

local instance _root_.WeilConjectures.CurveTrace.Twist.blockSquareComponentNonempty
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    Nonempty (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme :=
  (WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral (U.ι ≫ c) R s).nonempty

local instance _root_.WeilConjectures.CurveTrace.Twist.blockSquareBoundaryFinite {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] :
    IsFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) :=
  WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_finite d j

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (frameComponentNative
  descendedPerfectComponentNativeIso Index enumeration frameTotal_noetherian)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Square

variable (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
  (e : ℕ) (he : Nat.card k = p ^ e) (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)

local instance _root_.WeilConjectures.CurveTrace.Twist.squareLevelNeZero : NeZero (ℓ ^ (ν + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩


abbrev _root_.WeilConjectures.CurveTrace.Twist.compSupp : FiniteFields.Etale.SmallEtaleAbelianSheaf (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C :=
  WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s)
    (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))


abbrev _root_.WeilConjectures.CurveTrace.Twist.compSuppCounit : WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν ⟶
    WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) :=
  (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s)
    (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))).f

instance _root_.WeilConjectures.CurveTrace.Twist.compSuppCounit_restr_isIso :
    IsIso ((WeilConjectures.Etale.restr (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s)).map (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) := by
  have h₁ : IsIso ((WeilConjectures.Etale.restr (WeilConjectures.Etale.jCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s))).map (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) :=
    WeilConjectures.Etale.isIso_restr_counit _ _
  have h₂ : IsIso ((WeilConjectures.Etale.restr (WeilConjectures.Etale.jCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s)) ⋙ WeilConjectures.Etale.restr (WeilConjectures.CurveTrace.Twist.pieceComplIso c U R s).hom).map
      (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) := by
    rw [Functor.comp_map]; infer_instance
  have h₃ : IsIso ((WeilConjectures.Etale.restr ((WeilConjectures.CurveTrace.Twist.pieceComplIso c U R s).hom ≫ WeilConjectures.Etale.jCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s))).map
      (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) :=
    (NatIso.isIso_map_iff (WeilConjectures.Etale.restrCompIso (WeilConjectures.CurveTrace.Twist.pieceComplIso c U R s).hom (WeilConjectures.Etale.jCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s))) _).2 h₂
  exact WeilConjectures.CurveTrace.Twist.isIso_restr_congr (WeilConjectures.CurveTrace.Twist.pieceComplIso_fac c U R s) _ h₃


def _root_.WeilConjectures.CurveTrace.Twist.componentSupportMap :
    (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).obj
        ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))).obj
          (WeilConjectures.Etale.const _ (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))) ⟶
      (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f).obj (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν) :=
  ((WeilConjectures.Etale.shriekAdj (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).homEquiv _ _).symm
    ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))).map
        (WeilConjectures.CurveTrace.GaloisPush.supportPhi (a := WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) _ (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
        (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))
        (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) (WeilConjectures.CurveTrace.Twist.pieceToCompact_isPullback c U R s)).inv.app _)

omit [Fact ℓ.Prime] in
theorem _root_.WeilConjectures.CurveTrace.Twist.componentSupportMap_transpose :
    (WeilConjectures.Etale.shriekAdj (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).unit.app _ ≫
        (WeilConjectures.Etale.restr (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).map (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν) =
      (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))).map
          (WeilConjectures.CurveTrace.GaloisPush.supportPhi (a := WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) _ (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
          (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))
          (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) (WeilConjectures.CurveTrace.Twist.pieceToCompact_isPullback c U R s)).inv.app _ := by
  have h := ((WeilConjectures.Etale.shriekAdj (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).homEquiv _ _).apply_symm_apply
    ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))).map
        (WeilConjectures.CurveTrace.GaloisPush.supportPhi (a := WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) _ (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
        (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))
        (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) (WeilConjectures.CurveTrace.Twist.pieceToCompact_isPullback c U R s)).inv.app _)
  rw [Adjunction.homEquiv_unit] at h
  exact h

instance _root_.WeilConjectures.CurveTrace.Twist.supportPhi_isIso : IsIso (WeilConjectures.CurveTrace.GaloisPush.supportPhi (a := WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s)
    (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)) := by
  unfold WeilConjectures.CurveTrace.GaloisPush.supportPhi
  infer_instance


instance _root_.WeilConjectures.CurveTrace.Twist.componentSupportMap_isIso : IsIso (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν) := by
  have hε := WeilConjectures.CurveTrace.Twist.isIso_shriek_counit_of_iso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
    (WeilConjectures.CurveTrace.Twist.componentPushIso c U R s (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) ≪≫
      (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f).mapIso
        ((WeilConjectures.CurveTrace.Twist.componentShriekIso c U R s (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))).symm ≪≫
          (WeilConjectures.Etale.shriek (WeilConjectures.Etale.jCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s))).mapIso
            (WeilConjectures.CurveTrace.constantOpenCoefficientIso (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s) (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)).symm))
  rw [WeilConjectures.CurveTrace.Twist.componentSupportMap, Adjunction.homEquiv_counit]
  infer_instance

omit [Fact ℓ.Prime] in
include he in

theorem _root_.WeilConjectures.CurveTrace.Twist.frameBlock_coefficient_square (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    WeilConjectures.CurveTrace.Twist.frameBlockCoefficient c U R (ℓ ^ (ν + 1)) p g r (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫
        WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν =
      (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom).map (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν) ≫
        (WeilConjectures.Etale.bcMap (WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteSemilinearSquare (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r)
          (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.compact_tau c U R p e he g r s hs))).app
            (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν) ≫
        (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f).map
          (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
            (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
            (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
            (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) := by
  have : IsIso (WeilConjectures.CurveTrace.Twist.mixF c U R p g r) := by rw [WeilConjectures.CurveTrace.Twist.mixF_eq]; infer_instance
  have Hι : IsPullback (WeilConjectures.CurveTrace.Twist.pieceAut c U R p g r s hs).hom (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))
      (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)) (WeilConjectures.CurveTrace.Twist.mixF c U R p g r) :=
    IsPullback.of_horiz_isIso ⟨WeilConjectures.CurveTrace.Twist.piece_mixed c U R p e he g r s hs⟩
  have Ha : IsPullback (WeilConjectures.CurveTrace.Twist.pieceAut c U R p g r s hs).hom (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s)
      (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs).hom :=
    IsPullback.of_horiz_isIso ⟨WeilConjectures.CurveTrace.Twist.piece_return c U R p e he g r s hs⟩
  have hv := WeilConjectures.CurveTrace.GaloisPush.support_hv Ha (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) (WeilConjectures.CurveTrace.Twist.compSuppCounit c U R s ℓ ν)
    _ (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient_fac (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
      (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
      (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
      (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))
  have T := WeilConjectures.CurveTrace.GaloisPush.component_transport (WeilConjectures.CurveTrace.Twist.pieceToCompact_isPullback c U R s) (WeilConjectures.CurveTrace.Twist.openSq c U p r)
    (WeilConjectures.CurveTrace.Twist.mixSq c U R p g r) Hι
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteSemilinearSquare (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r)
      (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.compact_tau c U R p e he g r s hs)) Ha
    (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) (WeilConjectures.CurveTrace.Twist.mixPsi_canonical c U R (ℓ ^ (ν + 1)) p g r) _ _ hv
    (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν) (WeilConjectures.CurveTrace.Twist.componentSupportMap_transpose c U R s ℓ ν)
  have hb := WeilConjectures.CurveTrace.Twist.blockIn_blockOut_self c U R (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)
  rw [WeilConjectures.CurveTrace.Twist.blockOut_eq] at hb
  simp only [WeilConjectures.CurveTrace.Twist.frameBlockCoefficient, Category.assoc]
  rw [WeilConjectures.CurveTrace.Twist.frameMixed_closed, WeilConjectures.CurveTrace.Twist.blockOut_eq]
  simp only [Category.assoc]
  rw [T, ← CategoryTheory.Functor.map_comp_assoc, reassoc_of% hb]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale


def _root_.WeilConjectures.CurveTrace.Twist.componentSupportIso :
    WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameComponentNative c U R (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≅
      DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedObject (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s)
        (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))) :=
  (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.nativeFunctor (WeilConjectures.Etale.geom c)).mapIso (asIso (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν)) ≪≫
    WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushNativeIso (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν)

include he in

theorem _root_.WeilConjectures.CurveTrace.Twist.frameBlock_component_square (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    WeilConjectures.CurveTrace.Twist.frameBlock c U R p ℓ ν hm g r (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ (WeilConjectures.CurveTrace.Twist.componentSupportIso c U R s ℓ ν).hom =
      (WeilConjectures.CurveTrace.Twist.componentSupportIso c U R s ℓ ν).hom ≫
        DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived
          (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs).hom (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν)
          (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
            (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
            (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
            (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))) := by
  have K := WeilConjectures.CurveTrace.Twist.frameBlock_coefficient_square c U R p s e he ℓ ν g r hs
  have conj := WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_conj (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom
    (asIso (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν))
    (WeilConjectures.CurveTrace.Twist.frameBlockCoefficient c U R (ℓ ^ (ν + 1)) p g r (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))
  have hK : (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom).map (asIso (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν)).inv ≫
      WeilConjectures.CurveTrace.Twist.frameBlockCoefficient c U R (ℓ ^ (ν + 1)) p g r (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫
        (asIso (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν)).hom =
      WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteSemilinearCoefficientMap (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r)
        (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.compact_tau c U R p e he g r s hs)
        (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν) (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν)
        (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
          (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
          (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
          (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) := by
    rw [asIso_hom, K, ← CategoryTheory.Functor.map_comp_assoc, asIso_inv, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteSemilinearCoefficientMap]
  rw [hK] at conj
  have L := WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushNativeIso_semilinear (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r)
    (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.compact_tau c U R p e he g r s hs)
    (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν) (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν)
    (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
      (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
      (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
      (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))
  have c' : DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom
        (WeilConjectures.CurveTrace.Twist.compSupport c U R (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))
        (WeilConjectures.CurveTrace.Twist.frameBlockCoefficient c U R (ℓ ^ (ν + 1)) p g r (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s))) ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.nativeFunctor (WeilConjectures.Etale.geom c)).map (asIso (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν)).hom =
      (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.nativeFunctor (WeilConjectures.Etale.geom c)).map (asIso (WeilConjectures.CurveTrace.Twist.componentSupportMap c U R s ℓ ν)).hom ≫
        DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r).hom
          ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f).obj (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν))
          (WeilConjectures.CurveTrace.ParallelComponents.Comparison.finiteSemilinearCoefficientMap (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f (WeilConjectures.CurveTrace.Twist.frameTauAut c p ^ r)
            (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.compact_tau c U R p e he g r s hs)
            (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν) (WeilConjectures.CurveTrace.Twist.compSupp c U R s ℓ ν)
            (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
              (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
              (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
              (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))))) := by
    rw [← conj, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [WeilConjectures.CurveTrace.Twist.frameBlock_pullback, WeilConjectures.CurveTrace.Twist.componentSupportIso, Iso.trans_hom, Functor.mapIso_hom, reassoc_of% c', Category.assoc,
    L]


def _root_.WeilConjectures.CurveTrace.Twist.componentCoconeIsoSq :
    WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameComponentNative c U R (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≅
      DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s)) :=
  WeilConjectures.CurveTrace.Twist.componentSupportIso c U R s ℓ ν ≪≫
    WeilConjectures.CurveTrace.constantOpenCoconeNativeIso (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s) (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
      (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)

include he in

theorem _root_.WeilConjectures.CurveTrace.Twist.frameBlock_cocone_square (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s) :
    WeilConjectures.CurveTrace.Twist.frameBlock c U R p ℓ ν hm g r (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ (WeilConjectures.CurveTrace.Twist.componentCoconeIsoSq c U R p s ℓ ν hℓp).hom =
      (WeilConjectures.CurveTrace.Twist.componentCoconeIsoSq c U R p s ℓ ν hℓp).hom ≫
        DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
            (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
            (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
            (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
            (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) := by
  have h₁ := WeilConjectures.CurveTrace.Twist.frameBlock_component_square c U R p s e he ℓ ν hm g r hs
  have h₂ := WeilConjectures.CurveTrace.Twist.returnOpenCocone_native_square (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
    (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
    (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
    (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
    (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)
  rw [WeilConjectures.CurveTrace.Twist.componentCoconeIsoSq, Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]


theorem _root_.WeilConjectures.CurveTrace.Twist.frameBlock_cocone (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) :
    ∃ ψ : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameComponentNative c U R (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≅
        DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s)),
      ∀ hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s,
        WeilConjectures.CurveTrace.Twist.frameBlock c U R p ℓ ν hm g r (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ ψ.hom =
          ψ.hom ≫ DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
              (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
              (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
              (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
              (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) :=
  ⟨WeilConjectures.CurveTrace.Twist.componentCoconeIsoSq c U R p s ℓ ν hℓp, WeilConjectures.CurveTrace.Twist.frameBlock_cocone_square c U R p s e he ℓ ν hℓp hm g r⟩

end Square

end WeilConjectures.CurveTrace.Twist

end


