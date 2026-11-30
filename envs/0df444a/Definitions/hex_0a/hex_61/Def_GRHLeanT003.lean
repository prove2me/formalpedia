-- Prove2me | Definitions.hex_0a.hex_61.Def_GRHLeanT003
-- name    : GRHLeanT003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-27T13:57:19.325883+00:00
-- url     : https://prove2.me/theorems/0a616d24-c3a3-51ae-9745-5397d6e870b9
-- title:
--   Definitions bundle GRHLeanT003 — the fields E_s = K(ζ_{N₁}), their places and classes (GRHLean, level 2b)
-- statement:
--   A definitions bundle of the second top-down cut (level 2b) of the compact Lean proof of GRH for Dirichlet $L$-functions ([lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) at commit 72fead1, folder `grh-compact/src`; Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), in its port to Lean 4.33.1 and Mathlib 0df444a3 with every declaration under the namespace `GRHLean`. It imports `Def_GRHLeanT001`.
--
--   **What the level-2b statements use** (mostly from `New/Data/Different.lean` and `Lib/General/NumberTheory/QuadField.lean`), for parameters $P = (N_0, d)$ and $s \in \mathbb N$:
--   - `QuadField d` $= \mathbb Q(i\sqrt d) \subseteq \mathbb C$ (an intermediate field of $\mathbb C/\mathbb Q$), with its number-field, totally complex, CM and quadratic instances; `Parameters.K` $= K$; complex conjugation on $\mathcal O_K$ as its `StarRing` (`instStarRingRingOfIntegers_solutions`, via `starRingOfInvolution`);
--   - `Parameters.Mω s` $= (N_0d)^{s+6}$; `Parameters.E s` $= K(\zeta_{N_1})$, Mathlib's `CyclotomicField` over $K$ of order $N_1 = N_0\,3^{\lfloor\log_3 s\rfloor+5}2^s$, with its instances (number field, abelian Galois over $\mathbb Q$ and over $K$, totally complex, cyclotomic, and the CM type `instCMTypeE`); `Parameters.Φ s`, its infinite places;
--   - the group structure on the places (`instCommGroupΦ`, `galOfPlace`): transported from $\mathrm{Gal}(E_s/K)$ along $g \mapsto$ the place of $\iota\circ g$, for a fixed but unspecified $K$-embedding $\iota : E_s \to \mathbb C$ (Mathlib's `IsAlgClosed.lift`); `placeMulEquiv`, the isomorphism of the places with $(\mathbb Z/N_1)^\times$ through the cyclotomic character ($\sigma(\zeta) = \zeta^a$); `placeOfInt ν`, the place of class $\nu$ for $\nu$ a unit modulo $N_1$ and the identity place otherwise; `ζ` and `zetaInt`, a primitive $N_1$-th root of unity in $E_s$ and in its ring of integers.
--
--   **Also carried along.** Library declarations that the carved modules declare and these instances can see: `CMType`, the regular representation `rightRegular`, orbit measures and cutoffs on locally compact groups (`IsCutoff`, `HasCutoff`, `orbitMeasure`, `Subgroup.qms`, with densities picked by `Classical.epsilon`), the algebraic closure `Ω` of $\mathbb Q$ with the Krull topology on its Galois group, pro-Galois extensions and `fixedFieldOf`, the cyclotomic character `cycCharMod`, `cycloField`, `DiscreteModule`, `sigmaSign`, the Gauss-sum embedding `QuadField.nonempty_algHom_of_isPrimitiveRoot` (a specific homomorphism sending $\sqrt{-d}$ to the quadratic Gauss sum, despite its name), Weierstrass $\wp$ analyticity, `linearSeries`, `CMLattice.monomialDeg`, `eichlerMap`, `twoRho`, `entryMask`, `diagChar`, `IsBorelMatrix`, `IsKDominant`, `HasHolGap`, and the lemmas they rest on (one of them, `isFiniteMeasure_quotMeasure_of_cocompact`, is about a measure on the group itself). None of them enters the level-2b statements.
--
--   The declarations are the source's, carved mechanically: the carve reorders them and restates the namespaces and `open`s each needs. One proof is restated: the involutivity of the conjugation of $\mathcal O_E$ in `instStarRingRingOfIntegers_solutions` is proved from that of complex conjugation (`IsCMField.coe_ringOfIntegersComplexConj`), where the source's `aesop_cat` relies on simp lemmas this bundle does not have. The source's project options `maxHeartbeats 4000000` and `maxSynthPendingDepth 3` are stated as `set_option` lines.
--
--   **Contents.** 125 declarations: 43 definitions or abbreviations, 1 structure, 2 classes, 29 instances and 50 lemmas.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Different.lean, the fields E_s of the parameters, their places with the group structure and classes (Parameters.E, Φ, placeMulEquiv, placeOfInt, Mω, QuadField), with the instances and lemmas they rest on

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_22.hex_43.Def_GRHLeanT001

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.CoprimeValuation
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Places, completions, adeles, integral adeles, maps under field embeddings, CM
conjugation. -/

noncomputable section

open _root_.Ideal _root_.IsDedekindDomain _root_.Set _root_.Classical _root_.Filter _root_.IsLocalRing _root_.NumberField _root_.RestrictedProduct
  _root_.Valued _root_.GRHLean.WithZero _root_.WithZero _root_.WithZeroTopology _root_.Ideal.IsDedekindDomain _root_.IsDedekindDomain.HeightOneSpectrum
  _root_.UniformSpace.Completion _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletion

export _root_.GRHLean.PlaceEmbedding (Φ mk_Φ)

/-- E is a CM number field equipped with a CM type: for each infinite place w of E, a chosen
complex embedding of E that induces w. -/
class CMType (E : Type*) [Field E] extends NumberField E, IsCMField E, PlaceEmbedding E

variable {E : Type*}
  [Field E]
  [NumberField E]
  {K L : Type*}
  [Field K]
  [NumberField K]
  [Field L]
  [NumberField L]
  (f : K →+* L)
  (x : 𝓞 K)
  (x : K)

/-- The structure of ring with involution on a commutative ring R given by a ring endomorphism
whose square is the identity. -/
abbrev starRingOfInvolution {R} [CommRing R] (star : R →+* R) (star_involutive :
  (⇑star).Involutive) : StarRing R := by refine' { star, .. } <;> grind

variable (x : 𝓞 K)

section

variable {u}
  (x : K)
  [IsCMField E]

instance instStarRingRingOfIntegers_solutions : StarRing (𝓞 E) :=
  starRingOfInvolution (IsCMField.ringOfIntegersComplexConj E) (fun x ↦ RingOfIntegers.ext (by simp [IsCMField.coe_ringOfIntegersComplexConj]))

end

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.PartialDerivComm
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Amitsur's formula for the characteristic polynomial of a sum (integrality
consequence). Only the integrality consequence is treated, namely that if an algebra is spanned by
elements whose characteristic polynomials have coefficients in a smaller ring, then all its elements
have this property. This also holds for square matrices over the algebra, read as block matrices.
Source: S. A. Amitsur, On the characteristic polynomial of a sum of matrices, Linear and Multilinear
Algebra 8 (1980), no. 3, 177-182; G. Chenevier, The p-adic analytic space of pseudocharacters, 2014,
(1.5).

Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Characteristic polynomials over a subring pass from spanning elements to the whole
algebra. Abstract Hecke operators, level eigenspaces, weighted class sums, indices of compact open
subgroups. Jacobi's formula: derivative of the determinant at the identity is the trace. -/

open _root_.Polynomial _root_.AdjoinRoot _root_.ComplexOrder _root_.GRHLean.DoubleCoset _root_.DoubleCoset _root_.Fintype _root_.Function _root_.IsLocallyConstant _root_.GRHLean.Matrix _root_.Matrix
  _root_.MeasureTheory _root_.Submodule

variable {B A n Λ} [CommRing B] [CommRing A] [Fintype n] [Algebra B A] [Ring Λ] [Algebra B Λ]

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

attribute [simp↓ low] finsum_eq_sum_of_fintype

/-- A representation is applied to a group element. -/
instance instCoeFunRepForallEndV_solutions : CoeFun (Rep A G) (G → Module.End A ·) := ⟨(·.ρ)⟩

/-- The right regular representation of G on functions G → W: (g·F)(x) = F(xg). -/
@[simps! apply_apply] def rightRegular : Representation A G (G → W) := by
  use! fun g ↦ .funLeft A W (· * g) <;> aesop (add simp mul_assoc)

variable {A G W} (π : Representation A G W) (K Γ K' : Subgroup G)

variable {K H : Subgroup G} {Δ} [Group Δ] {π : Representation A G W}

variable [TopologicalSpace G] [IsTopologicalGroup G] (hK : @IsCompact G _ K) (hH : @IsOpen G _ H)

/-- A function on a topological group that is invariant under right translation by all elements
of a neighbourhood of 1 is locally constant. -/
@[to_additive] lemma isLocallyConstant_of_eventually_mul {X}
  {f : G → X} (e : ∀ᶠ k in nhds 1, ∀ x, f (x * k) = f x) :
  IsLocallyConstant f := (iff_eventually_eq f).2 (map_mul_left_nhds_one · ▸ e.mono (by tauto))

include hH

include hK

open _root_.IsCompact in
@[to_additive relIndex_ne_zero_add] lemma IsCompact.relIndex_ne_zero : H.relIndex K ≠ 0 :=
  have := hK.compactSpace
  (Subgroup.quotient_finite_of_isOpen _ hH.preimage_val).card_pos.ne'

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]

/-- For a left invariant Borel measure μ on a Hausdorff topological group, a compact subgroup K
and an open subgroup H, one has [K : H ∩ K]·μ(H ∩ K) = μ(K). -/
@[to_additive] lemma relIndex_mul_measure_inf : H.relIndex K * μ ↑(H ⊓ K) = μ K := by
  have e : MeasurableEmbedding K.subtype := .subtype_coe hK.measurableSet
  simpa [↓e.comap_apply, ↓← Subgroup.coe_map] using! @Subgroup.index_mul_measure _ _ _ _ _
    ⟨hK.relIndex_ne_zero hH⟩ (e.2 hH.measurableSet) _ (.comap μ e)

@[to_additive measure_inter_eq_inv_relIndex_add] lemma measure_inter_eq_inv_relIndex (h : μ K = 1) :
  μ (H ∩ K) = (↑(H.relIndex K))⁻¹ := by
  simp [ENNReal.eq_inv_of_mul_eq_one_left (h ▸ relIndex_mul_measure_inf hK hH μ)]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Measure.SubgroupIntegral
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of measure and integration (textbook or folklore).

Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Quotient measure defined by a cutoff weight of mass one on each orbit. Haar integrals
over subgroups: translation, character orthogonality, sums over finite quotients. -/

open _root_.AddSubgroup _root_.MeasureTheory _root_.Set

attribute [simp] lintegral_count withDensity_smul_measure ENNReal.tsum_prod' ENNReal.tsum_mul_left
  ENNReal.tsum_mul_right

variable {H X G} [MeasurableSpace H] [MeasurableSpace X] [SMul H X] (ν : Measure H) (μ : Measure X)
  [Group G] (N : Subgroup G) [TopologicalSpace G]

open _root_.Subgroup in
/-- The subgroup N of G is cocompact: there is a compact C ⊂ G such that every g has a translate
γg in C with γ ∈ N. -/
@[to_additive AddSubgroup.Cocpt] abbrev Subgroup.Cocpt := ∃ C, IsCompact C ∧ ∀ g, ∃ γ ∈ N, γ * g ∈ C

open _root_.Subgroup in
/-- The function F on G is left invariant under the subgroup N: F(γg) = F(g) for all γ ∈ N and g
∈ G. -/
@[simp] abbrev Subgroup.FixesLeft {W} (F : G → W) := ∀ γ ∈ N, ∀ g, F (γ * g) = F g

/-- The property that β: X → [0, ∞] is measurable and ∫_H β(hx) dν(h) = 1 for every x in X. -/
@[to_additive IsAddCutoff] def IsCutoff β := Measurable β ∧ ∀ x : X, ∫⁻ h, β (h • x) ∂ν = 1

/-- The measure βμ on X for a chosen cutoff β of the action of (H, ν); integrating an
H-invariant function against it gives the integral over H\X. -/
@[to_additive addOrbitMeasure] noncomputable abbrev orbitMeasure :=
  μ.withDensity (Classical.epsilon (IsCutoff ν))

/-- The hypothesis that the action of H, with measure ν, on X admits a cutoff: a measurable
weight with integral one over each orbit. -/
@[to_additive HasAddCutoff] abbrev HasCutoff X [MeasurableSpace X] [SMul H X] := Fact
    (∃ β, IsCutoff (X := X) ν β)

@[to_additive] instance (priority := high) mulActionSubgroupSelf : MulAction N G := inferInstance

@[to_additive] instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance

open _root_.Subgroup in
/-- The measure `orbitMeasure` on G for counting measure on the subgroup N and μ on G: μ weighted by
a chosen cutoff, computing integrals over N\G. -/
@[to_additive AddSubgroup.qms] noncomputable abbrev Subgroup.qms [MeasurableSpace G]
    (μ : Measure G := by volume_tac) := orbitMeasure (@Measure.count N _) μ

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Analysis.ZpowSum
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas (textbook or folklore) of algebraic number theory, commutative algebra and
analysis.

This file: General facts on differents, root discriminants; ramified ideals divide the different.
One-dimensional Sobolev trace inequality, iterated at a cube corner for families. -/

open _root_.Ideal _root_.Set _root_.ENNReal _root_.Fintype _root_.Function _root_.MeasureTheory _root_.Module _root_.NumberField _root_.MeasureTheory.Measure

open scoped _root_.Algebra _root_.Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

/-- The number of infinite places of the number field K. -/
noncomputable abbrev numInfPlaces := card (InfinitePlace K)

/-- The degree over ℚ of a totally complex number field is twice its number of infinite places. -/
lemma finrank_eq_two_mul_card_infinitePlace :
  finrank ℚ K = 2 * numInfPlaces K := by simp +arith [← InfinitePlace.sum_mult_eq]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.QuotientMeasure.Packing
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of real and complex analysis (textbook or folklore).

Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Quotient integral via weights: independence of the weight and Weil's unfolding
formula. -/

open _root_.Classical _root_.Filter _root_.MeasureTheory _root_.Metric _root_.Module _root_.ProbabilityTheory _root_.Real _root_.MeasureTheory.Measure

to_additive_name_hint Quot AddQuot

variable {H X W Y} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [BorelSpace W] {F : X → Y} {f : X → W}

/-- Let ν on H have a cutoff on X, σ carry ρ to ν, and (z, l) ↦ σ(l)·T(z) carry m × ρ to μ, with
m, ρ s-finite, T measurable. For measurable H-invariant F, F under `orbitMeasure` ν μ and F∘T
under m are identically distributed. -/
@[to_additive identDistrib_addOrbitMeasure_of_unfold] lemma identDistrib_orbitMeasure_of_unfold
  [SMul H X] [MeasurableSMul₂ H X] {ν μ Z L} [MeasurableSpace Z] [MeasurableSpace L] {ρ} [SFinite ρ]
  [c : HasCutoff ν X] {σ : L → H} (s : MeasurePreserving σ ρ ν) {T m} [@SFinite Z _ m] (h :
  MeasurePreserving (fun p ↦ σ p.2 • T p.1) (m.prod ρ) μ) (hF : Measurable F) (hT :
  Measurable T) (hi : ∀ (h : H) x, F (h • x) = F x) : IdentDistrib F (F ∘ T) (orbitMeasure ν μ) m :=
  (fun ⟨b, _⟩ _ ↦ ⟨by fun_prop, by fun_prop, ext_of_lintegral
  _ (by simp +contextual (disch := fun_prop) [lintegral_map, lintegral_withDensity_eq_lintegral_mul,
  *, ← h.lintegral_comp, lintegral_mul_const, lintegral_prod, Function.comp_def,
  s.lintegral_comp (b.fun_comp (measurable_smul_const _))])⟩) (epsilon_spec c.1) s.1

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X] {ν} [@SFinite H _ ν]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β} [IsInvInvariant ν] {S : Subgroup H}

@[to_additive] instance instMeasurableSMul₂SubtypeMemSubgroup_solutions : MeasurableSMul₂ S X := ⟨.smul (by fun_prop) measurable_snd⟩

/-- Let a group H act measurably on X, ν an s-finite measure on H, μ an s-finite H-invariant
measure on X, β : X → [0,∞] measurable. Then (x,h) ↦ hx pushes (βμ) × ν forward to μ with
density x ↦ ∫ β(h⁻¹x) dν(h). -/
@[to_additive] lemma measurePreserving_smul_prod {ν : MeasureTheory.Measure H} [@SFinite H _ ν]
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β : X → ENNReal} (m : Measurable β) :
    MeasurePreserving (fun p ↦ p.2 • p.1) ((μ.withDensity β).prod ν)
    (μ.withDensity fun x ↦ ∫⁻ h, β (h • x) ∂ν.inv) := ⟨by fun_prop,
  by ext; erw [map_apply, prod_apply_symm, withDensity_apply, lintegral_lintegral_swap,
       lintegral_map]; congr!
     rw [← (measurePreserving_smul ‹_› _).setLIntegral_comp_preimage, withDensity_apply]
     repeat measurability⟩

@[to_additive] lemma IsCutoff.measurePreserving :
    IsCutoff ν β → MeasurePreserving (fun p ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ
    | ⟨m, _⟩ => by convert measurePreserving_smul_prod m <;> simp_all

variable {V} {I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ} (hm : 0 < m) [c : HasCutoff ν X]

/-- Unfolding: let H act measurably on X with a cutoff, ν s-finite and inversion invariant on H,
μ s-finite and H-invariant on X. Then (x, h) ↦ hx is measurable and carries βμ × ν to μ,
where βμ is `orbitMeasure` for the chosen cutoff β.

Known result: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity. -/
@[to_additive measurePreserving_addOrbitMeasure] lemma measurePreserving_orbitMeasure :
  MeasurePreserving (fun p ↦ p.2 • p.1)
  ((orbitMeasure ν μ).prod ν) μ := (epsilon_spec c.1).measurePreserving

/-- Unfolding: let H act measurably on X preserving the s-finite μ, with ν an s-finite
inversion-invariant measure on H admitting a cutoff. For measurable f : X → [0,∞],
integrating x ↦ ∫_H f(hx) dν over H\X gives ∫_X f dμ. -/
@[to_additive lintegral_addOrbitMeasure_lintegral] lemma lintegral_orbitMeasure_lintegral {f} :
    Measurable f → ∫⁻ x, ∫⁻ h, f (h • x) ∂ν ∂orbitMeasure ν μ = ∫⁻ x, f x ∂μ :=
    (.trans (lintegral_lintegral (by fun_prop)) <| measurePreserving_orbitMeasure.lintegral_comp ·)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.QuotientMeasure.Unimodular
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: invariant integration on a quotient (Weil's formula), unfolding and unimodularity.
For second countable groups, the quotient integral is integration against a measurable weight of
total mass one on each orbit, so no orbit space or section is needed to define it. Two vanishing
lemmas avoid unimodularity. Source: O. Kallenberg, Invariant measures and disintegrations with
applications to Palm and related kernels, Probab. Theory Related Fields 139 (2007) 285-310, Lemma
2.1 and Theorem 2.4 (as cited in D. Gentner, G. Last, Math. Z. 267 (2011), §2); for the classical
form, N. Bourbaki, Intégration VII, 1963.

Known result: Transference theorem comparing the covering radius of a lattice with the first minimum
of its dual. It is proved here with constant n squared in place of n/2, for any subgroup of a
Euclidean space whose dual has no short vector, by projecting along a short vector. It is applied to
hermitian lattices to give short bases. Source: Lagarias-Lenstra-Schnorr, Korkin-Zolotarev bases and
successive minima of a lattice and its reciprocal lattice, Combinatorica 10 (1990), 333–348 (sharp
form in Banaszczyk, Math. Ann. 296 (1993)).

This file: Proper actions have cutoff weights; discrete subgroups; unfolding a sum over a lattice.
Covering radius of a subgroup at most n² over the first minimum of its dual. Quotient measure under
equivariant measure-preserving maps and right translation. Groups with a lattice are unimodular;
cocompact discrete subgroups have finite covolume. -/

open _root_.Module _root_.Classical _root_.ENNReal _root_.GRHLean.Matrix _root_.Matrix _root_.MeasureTheory _root_.NeZero _root_.ProbabilityTheory _root_.Set _root_.Submodule
  _root_.LinearMap.BilinForm _root_.MeasureTheory.Measure

variable {I H X G} [MeasurableSpace I] [MeasurableSpace H] [Countable I] [Group G]
  [MeasurableSingletonClass I] [MeasurableSingletonClass H] [MeasurableSpace X] [TopologicalSpace G]

variable [Group H] [MeasurableMul H] [TopologicalSpace H] (Γ N : Subgroup G) [DiscreteTopology Γ]

/-- Proper actions have cutoffs. -/
@[to_additive hasAddCutoff_of_proper] instance hasCutoff_of_proper [MulAction H X]
    [MeasurableSMul₂ H X] {ν} [@SFinite H _ ν] [IsMulRightInvariant ν] [TopologicalSpace X]
    [c : SigmaCompactSpace X] [T2Space X] [OpensMeasurableSpace X] [ProperSMul H X]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] : HasCutoff ν X := have ⟨K, hK, _⟩ := c
  have p x : ∃ n, 0 < ν ((· • x) ⁻¹' K n) := by
    by_contra; simp_all [← preimage_iUnion, ← measure_iUnion_null_iff]
  have m n := measurable_measure_prodMk_right (measurable_smul (hK n).measurableSet)
  ⟨_, .find (fun n ↦ (m n).inv.indicator (hK n).measurableSet) (m · measurableSet_Ioi) p, by
  simpa [indicator, preimage, fun (x : X) n ↦ by simpa [mul_smul] using (measure_preimage_mul_right
    ν · {h | h • x ∈ K n})] using fun x ↦ (lintegral_indicator_const (measurable_smul_const x (hK
    _).measurableSet) _).trans (ENNReal.inv_mul_cancel (Nat.find_spec (p _)).ne' (by simpa using!
    (ProperSMul.isCompact_setOfPred_inter_nonempty isCompact_singleton (hK _)).measure_ne_top))⟩

@[to_additive] instance instIsHaarMeasureCountOfDiscreteTopology_solutions [DiscreteTopology H] : IsHaarMeasure (@count H _) := by
  refine' {..} <;> aesop (add simp isCompact_iff_finite)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ] {E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ}

@[to_additive] instance instCountableSubtypeMemSubgroup_solutions : Countable Γ := countable_of_Lindelof_of_discrete

@[to_additive addCutoff] instance hasCutoff_count : HasCutoff (@count Γ _) G := inferInstance

variable {Γ : Subgroup G} [DiscreteTopology Γ] {H X : Type*} {H' Y Z} [MeasurableSpace H]
  [MeasurableSpace X] [MeasurableSpace H'] [MeasurableSpace Y] [MeasurableSpace Z] [Group H]

/-- Let σ : (H,ν) → (H',ν'), T : (X,μ) → (Y,μ') preserve measure, T(hx) = σ(h)T(x); ν, μ
s-finite, ν inversion invariant, μ H-invariant, ν, ν' with cutoffs. For measurable
H'-invariant F, F∘T and F are identically distributed for the quotient measures. -/
@[to_additive identDistrib_addOrbitMeasure_comp] lemma identDistrib_orbitMeasure_comp [MulAction H
  X] [MeasurableInv H] [MeasurableSMul₂ H X] {ν : Measure H} [@SFinite H _ ν] [ν.IsInvInvariant]
  {μ : MeasureTheory.Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] [HasCutoff ν X]
  [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' μ'} [HasCutoff ν' Y] {σ} (hσ : MeasurePreserving σ ν ν')
  {T} (hT : MeasurePreserving T μ μ') (h : ∀ h x, T (h • x) = (σ h : H') • T x) {F : Y → Z}
  (hi : ∀ (h : H') y, F (h • y) = F y) (hF : Measurable F := by fun_prop) : IdentDistrib (F <|
  T ·) F (orbitMeasure ν μ) (orbitMeasure ν' μ') := (identDistrib_orbitMeasure_of_unfold hσ
  (by simpa [← h] using! hT.comp measurePreserving_orbitMeasure) hF hT.1 hi).symm

variable (μ)

/-- A cocompact discrete subgroup has finite covolume: if Γ is discrete in a second countable
locally compact group G and a compact set meets every orbit Γg, the quotient of Haar measure
by Γ is finite. -/
@[to_additive isFiniteMeasure_addOrbitMeasure] lemma isFiniteMeasure_quotMeasure_of_cocompact :
  Γ.Cocpt → IsFiniteMeasure (Γ.qms μ) | ⟨_, c, h⟩ => ⟨by
  grw [← (measurePreserving_orbitMeasure (ν := @count Γ _) (μ := μ).measure_preimage_le _).trans_lt
    c.measure_lt_top, prod_apply_symm (c.measurableSet.preimage (by fun_prop)), lintegral_count,
    ← measure_iUnion_le, iUnion_eq_univ_iff.2 (by simpa)]⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.Embeddings
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Complex embeddings of a totally complex field come in conjugate pairs. -/

open _root_.NumberField _root_.Polynomial _root_.NumberField.ComplexEmbedding _root_.NumberField.InfinitePlace _root_.GRHLean.Finset _root_.Finset _root_.NumberField.IsTotallyComplex


variable {E} [Field E] [IsTotallyComplex E]

@[to_additive] lemma prod_embeddings_eq_prod_pairs [NumberField E]
  [PlaceEmbedding E] {M} [CommMonoid M] (F : (E →+* ℂ) → M) : ∏ σ, F σ = ∏ v, F (Φ v) * F (conjugate
  (Φ v)) := prod_fiberwise _ mk F ▸ by congr!; apply prod_eq_mul <;> grind [mk_Φ, mk_eq_iff]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.AdditiveCharBasic
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Standard additive character: conductor is the different, non-degeneracy, field is own
annihilator. -/


open _root_.NumberField _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.AddChar _root_.FractionalIdeal _root_.GRHLean.Finset _root_.Finset _root_.Algebra _root_.Int _root_.Finset.Int _root_.NumberField.InfinitePlace
variable {E} [Field E] [NumberField E]
attribute [local simp] map_neg_eq_inv

variable [IsTotallyComplex E] [PlaceEmbedding E]

lemma abs_norm_eq_prod_norm_sq (x : E) : |↑(norm ℚ x)| = ∏ v, ‖Φ v x‖ ^ 2 :=
  mod_cast prod_eq_abs_norm x ▸ by simp [← apply]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Profinite Galois groups, local fields, places, decomposition, inertia, Frobenius,
cyclotomic character. -/

noncomputable section

open _root_.NumberField _root_.Pointwise _root_.MulAction _root_.Units _root_.NumberField.Units _root_.MulSemiringAction _root_.ValuationSubring _root_.SetLike


/-- A fixed algebraic closure of ℚ. -/
def Ω := AlgebraicClosure ℚ deriving Field, IsAlgClosed, CharZero

instance instIsAlgebraicRatΩ : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ

variable (O Γ : Type*) (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

/-- The profinite group Γ acts on the Galois extension Ω/K as its Galois group, with open
stabilisers. -/
class IsProGalois [TopologicalSpace Γ] extends IsGaloisGroup Γ K Ω, IsGalois K Ω,
    IsTopologicalGroup Γ, CompactSpace Γ, TotallyDisconnectedSpace Γ where
  isOpen_stabilizer (x : Ω) : @IsOpen Γ _ (stabilizer Γ x)

variable {Ω} (A : ValuationSubring Ω)

/-- For a valuation subring A of Ω and x in K, the value of the image of x in Ω under the
multiplicative valuation attached to A. -/
abbrev valuationVia x := A (algebraMap K Ω x)

attribute [local simp↓] mul_smul smul_sub

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.LocalDefs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.mulActionSubgroupSelf _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
(known result; see Lib.ClassField.Local.ArtinMapAtPlace).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Definitions: uniformiser, order, cyclotomic character, local invariant, local Artin map,
chosen place. -/

noncomputable section

open _root_.NumberField _root_.Units _root_.NumberField.Units _root_.Classical


variable {Γ K Ω} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] (A :
  ValuationSubring Ω) [TopologicalSpace Γ]

/-- For a subgroup H of Γ, the intermediate field of Ω/K consisting of the elements fixed by H. -/
abbrev fixedFieldOf [IsProGalois Γ K Ω] (H : Subgroup Γ) : IntermediateField K Ω :=
  FixedPoints.intermediateField H

section

variable (Ω)
  [IsTopologicalGroup Γ]

/-- The cyclotomic character modulo N: the homomorphism Γ → (ℤ/N)^× giving the action of Γ on
the N-th roots of unity in Ω. -/
def cycCharMod N [NeZero N] [HasEnoughRootsOfUnity Ω N] := (modularCyclotomicCharacter
  Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N)).comp (MulSemiringAction.toRingAut Γ Ω)

end

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.ProfiniteGalois
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.mulActionSubgroupSelf _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Infinite Galois theory for an abstract profinite group: fixed fields, restriction,
continuity. -/

open _root_.Function _root_.MulSemiringAction _root_.InfiniteGalois _root_.GRHLean.Subgroup _root_.Subgroup _root_.Units _root_.IntermediateField _root_.IsScalarTower _root_.Module
  _root_.Fact _root_.Subtype _root_.DFunLike _root_.MulAction _root_.Topology _root_.algebraMap


instance instIsAlgClosureΩOfCharZero {K : Type*} [Field K] [CharZero K] [Algebra K Ω] : IsAlgClosure K Ω :=
  ⟨inferInstance, .tower_top (K := ℚ) K⟩

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]

section

variable (H U : Subgroup Γ) [h : @IsClosed Γ _ H] [Fact (@IsOpen Γ _ U)]

instance instIsProGaloisAlgEquivOfIsGalois [IsGalois K Ω] : IsProGalois Gal(Ω/K) K Ω := ⟨stabilizer_isOpen_of_isIntegral⟩

end

variable [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] (H U : Subgroup Γ) [h : @IsClosed Γ _ H]
  [Fact (@IsOpen Γ _ U)]

/-- A closed subgroup is the Galois group over its fixed field. -/
instance instIsProGaloisSubtypeMemSubgroupIntermediateFieldFixedFieldOf : @IsProGalois H (fixedFieldOf H) Ω _ _ _ inferInstance _ _ := ⟨(G.6 · |>.preimage_val)⟩

include G

lemma isLocallyConstant_smul x : IsLocallyConstant (· • x : Γ → Ω) :=
  @.of_discrete _ _ _ (QuotientGroup.discreteTopology (G.6 x)) (ofQuotientStabilizer Γ x)

variable {Γ' L Ω'} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Field Ω'] [Algebra L Ω']
  [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')

/-- Let Γ = Gal(Ω/K), Γ' = Gal(Ω'/L) and j : Ω → Ω' be a field embedding. Every map φ : Γ' → Γ
with j(φ(g)x) = g·j(x) for all g, x is continuous. -/
lemma continuous_of_equivariant_emb [IsProGalois Γ' L Ω'] {φ : Γ' → Γ} (e : ∀ g x, j (φ g • x) =
  g • j x := by tauto) : Continuous φ := let : UniformSpace Ω := ⊥
  ((continuous_pi (isLocallyConstant_smul · |>.continuous)).isClosedEmbedding
    fun _ _ ↦ G.faithful.1 ∘ congrFun).continuous_iff.2 (continuous_pi fun x ↦
    ((funext (e · x) ▸ isLocallyConstant_smul _).desc _ j j.injective).continuous)

variable (Γ Γ')

lemma toAlgAut_surjective : Surjective (toAlgAut Γ K Ω) := forall_imp (fixingSubgroup_fixedField
  ⟨MonoidHom.range _, (isCompact_range (continuous_of_equivariant_emb 1)).isClosed⟩).le
  (by aesop (add 1% forward (G.1.3.1)))

/-- Two embeddings j, j' of Ω in a field Ω' that agree on K differ by an element of Γ =
Gal(Ω/K): j'(x) = j(gx) for some g and all x. -/
lemma exists_smul_emb_eq j' (h : j.comp (algebraMap K Ω) = .comp j' (algebraMap ..)) :
    ∃ g : Γ, ∀ x, j (g • x) = j' x := by
  algebraize [j, j.comp (algebraMap K Ω)]
  simpa [ext_iff] using! (Normal.algHomEquivAut ..).symm.surjective.comp (toAlgAut_surjective Γ)
    ⟨_, ext_iff.1 h.symm⟩

variable {Γ Γ'} [Algebra K L] [Algebra L Ω] [MulSemiringAction Γ' Ω] [IsScalarTower K L Ω]
  [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)

/-- For K ⊂ L ⊂ Ω with Galois groups Γ and Γ', a homomorphism φ : Γ' → Γ compatible with the
actions on Ω is a closed embedding onto the subgroup fixing L, of index [L:K] (both 0 if
infinite). -/
lemma isClosedEmbedding_galois_restrict (e : ∀ g (x : Ω), φ g • x = g • x := by tauto) :
  IsClosedEmbedding φ ∧ φ.range = fixingSubgroup Γ (.range (algebraMap L Ω)) ∧ φ.range.index =
  finrank K L := by refine ⟨(continuous_of_equivariant_emb 1 e).isClosedEmbedding fun _ _ _ ↦
  J.faithful.1 (by simp_all [← e]),
  (and_iff_left_of_imp (by rw [·, (toAlgHom K L Ω).equivFieldRange.toLinearEquiv.finrank_eq,
  finrank_eq_fixingSubgroup_index, ← index_comap_of_surjective _ (toAlgAut_surjective Γ)]; rfl)).2
  (le_antisymm ?_ fun g _ ↦ (exists_smul_emb_eq _ 1 (toRingHom _ Ω g) ?_).imp fun _ _ ↦
  G.faithful.1 ?_)⟩ <;> simp_all [LE.le, mem_fixingSubgroup_iff, ext_iff]

lemma fixedFieldOf_fixingSubgroup L : fixedFieldOf (fixingSubgroup Γ (SetLike.coe L)) = L :=
  .trans (by
  ext; simp [(toAlgAut_surjective Γ).forall, mem_fixingSubgroup_iff]) (fixedField_fixingSubgroup L)

/-- Let Γ = Gal(Ω/K) and K ⊆ L ⊆ Ω. A subgroup V of Γ that acts as the Galois group of Ω/L is
the subgroup fixing L pointwise, and its index is [L : K] (both read as 0 if infinite). -/
lemma eq_fixingSubgroup_of_isProGalois {V : Subgroup Γ} [J : IsProGalois V L Ω] : V =
  fixingSubgroup Γ (.range (algebraMap L Ω))
  ∧ V.index = finrank K L := V.range_subtype ▸ (isClosedEmbedding_galois_restrict _).2

lemma finrank_fixedFieldOf : finrank K (fixedFieldOf H) = H.index :=
  eq_fixingSubgroup_of_isProGalois.2.symm

instance finiteDimensional_fixedFieldOf : FiniteDimensional K (fixedFieldOf U) :=
  .of_finrank_pos (finrank_fixedFieldOf U ▸ (U.quotient_finite_of_isOpen out).card_pos)

instance instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf [NumberField K] : NumberField (fixedFieldOf U) := .of_module_finite K _

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.GaloisCohomology.DiscreteUnits
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Module over Z/l^r with small l-torsion admits primitive relation with prescribed zeros.
Discrete modules with continuous action, restriction, exact sequences, functions on finite sets.
Counting in exact sequences; left exactness of continuous 1-cocycles. Trivialised cocycles:
extension from orbit representatives, corestriction, submultiplicative count in exact sequences.
Additive notation for the multiplicative group of the algebraic closure. -/

open _root_.Quotient _root_.AddMonoidHom _root_.GRHLean.AddSubgroup _root_.AddSubgroup _root_.Classical _root_.Function _root_.MulAction _root_.ZMod

variable {ℓ r k : ℕ} (R Γ : Type) [CommRing R] [Group Γ] [TopologicalSpace Γ]

/-- A discrete Γ-module over R: an R-module with the discrete topology and a continuous R-linear
action of the topological group Γ. -/
structure DiscreteModule where of ::
  {V : Type}
  [addCommGroup : AddCommGroup V]
  [moduleR : Module R V]
  [topologicalSpace : TopologicalSpace V]
  [discrete : DiscreteTopology V]
  ρ : Representation R Γ V
  continuous : Continuous (ρ · ·).uncurry := by
    simp [continuous_prod_of_discrete_right, LinearMap.pi, LinearMap.restrict_apply]; fun_prop

variable {G} [Group G] {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (M A :
  DiscreteModule R Γ)

attribute [instance] DiscreteModule.addCommGroup DiscreteModule.moduleR
  DiscreteModule.topologicalSpace DiscreteModule.discrete

attribute [fun_prop] DiscreteModule.continuous

namespace DiscreteModule

instance instCoeSortType : CoeSort (DiscreteModule R Γ) Type := ⟨V⟩

end DiscreteModule

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Cartan.ProjectiveModules
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Finiteness of the cokernel of the Cartan map, and Higman's criterion. It is stated
here for rational multiplicative functions on finite modules killed by a prime on which one element,
central modulo the level, fixes no nonzero vector, and projective is read as Higman's property. The
proof uses functions on two parallel affine hyperplanes, with no Brauer characters or Artin
induction. Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the
route by induction from cyclic subgroups in the local Euler characteristic formula, Milne,
Arithmetic Duality Theorems, I 2.10-2.12.

This file: Multiplicative function trivial on projective modules is trivial; Higman criterion,
dévissage. -/

namespace DiscreteModule

open _root_.MulAction _root_.Equiv _root_.QuotientGroup _root_.GRHLean.Finset _root_.Finset _root_.Equiv.Finset _root_.Finite _root_.Submonoid _root_.Function _root_.commutatorElement _root_.GRHLean.Subgroup _root_.Subgroup
  _root_.Module.End _root_.Fintype Fint
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (l n : ℕ) [F : Fact l.Prime]
  (U : OpenNormalSubgroup G) (Q : Subgroup G) [i : Finite (G ⧸ Q)] (z : G) (m j : ℕ) (A :
  DiscreteModule R G)

/-- The condition that the subgroup Q of G acts trivially on A. -/
abbrev TrivialOn := ∀ g ∈ Q, ∀ m, A.ρ g m = m

attribute [local simp] mul_smul QuotientGroup.eq compHom_smul_def TrivialOn

end DiscreteModule

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.CM.Sigma.SigmaFunction
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean
namespace PeriodPair end PeriodPair

/-! Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
(known result; see Lib.CM.Sigma.CurveTheta).

This file: From degree two on, theta functions have no common zero. Sigma function as odd canonical
theta function; zeros, dimension, addition formula. -/

open _root_.GRHLean.AddSubgroup _root_.AddSubgroup _root_.Complex _root_.ComplexConjugate _root_.Module _root_.GRHLean.PeriodPair _root_.PeriodPair _root_.Set

variable {V : Type}
  (L : PeriodPair)
  {f g : ℂ → ℂ}

/-- For a period lattice Λ and complex number w, the complex number 1 if w/2 lies in Λ and −1
otherwise. -/
noncomputable def sigmaSign w := ite (w / 2 ∈ L.lattice) (1 : ℂ) (-1)

attribute [local simp] Subtype.ext_iff funext_iff mul_pow sigmaSign

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.QuadField
attribute [-instance] _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.Subgroup.FixesLeft
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Imaginary quadratic field Q(√-d): degree, CM structure, integers, different, quadratic
character. -/

noncomputable section

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.AddChar


variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

variable (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M] {x y : M}

attribute [local simp] neg_eq_self NeZero.ne NeZero.pos mul_pow RingOfIntegers.ext_iff
attribute [local simp ←] ofReal_pow

/-- If a number field M contains primitive roots of unity of coprime orders n and d, then its
degree over ℚ is at least φ(d)φ(n). -/
lemma totient_mul_totient_le_finrank [NeZero d] [NumberField M] (c : n.Coprime d) (hx :
  IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y d) : d.totient * n.totient ≤ finrank ℚ M := by grind
  [n.totient_mul, c.lcm_eq_mul, hx.lcm_totient_le_finrank hy (cyclotomic.irreducible_rat (by simp))]

/-- The subfield K = ℚ(i√d) of ℂ. -/
def QuadField := ℚ⟮I * √d⟯

namespace QuadField

/-- The generator √−d = i√d of K = ℚ(i√d). -/
@[simps! coe] def sqrtNegD : QuadField d := AdjoinSimple.gen ..

@[local simp] lemma sqrtNegD_sq : sqrtNegD d ^ 2 = -d := by aesop

lemma isIntegral_sqrtNegD : IsIntegral ℚ (I * √d) := .of_pow two_pos (by simp [isIntegral_natCast])

instance instNumberFieldSubtypeComplexMemIntermediateFieldRat : NumberField (QuadField d) where
  to_finiteDimensional := adjoin.finiteDimensional (isIntegral_sqrtNegD d)

variable [h : Fact (d % 4 = 3)]

lemma minpoly_sqrtNegD : X ^ 2 - C (-d : ℚ) = minpoly ℚ (I * √d) :=
  minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Fact.out
  (sq_nonneg · |>.not_gt <| by simp [·])) (by simp) (by monicity!)

lemma finrank_K : finrank ℚ (QuadField d) = 2 :=
  adjoin.finrank (isIntegral_sqrtNegD d) ▸ minpoly_sqrtNegD d ▸ natDegree_X_pow_sub_C

instance instIsTotallyComplexSubtypeComplexMemIntermediateFieldRat : IsTotallyComplex (QuadField d) := ⟨fun _ ↦ not_isReal_iff_isComplex.1
  (by simpa [← map_pow] using sq_nonneg <| embedding_of_isReal · (sqrtNegD d))⟩

instance instUniqueInfinitePlaceSubtypeComplexMemIntermediateFieldRat : Unique (InfinitePlace (QuadField d)) := ⟨⟨mk (val _).1⟩,
  (Fintype.card_le_one_iff.1 (by grind [finrank_eq_two_mul_card_infinitePlace, finrank_K]) · _)⟩

/-- For d ≡ 3 mod 4 and y with y² = −d in a field M of characteristic zero, the embedding of K =
ℚ(i√d) into M sending i√d to y. -/
def embOfSqrt (e : y ^ 2 = -d) : QuadField d →ₐ[ℚ] M :=
  (adjoin.powerBasis (isIntegral_sqrtNegD d)).lift y (by simp [minpoly_gen, ← minpoly_sqrtNegD, e])

open _root_.Subalgebra _root_.Int _root_.Algebra _root_.Ideal _root_.NumberField.Ideal _root_.ZMod

/-- For a prime d ≡ 3 mod 4, the field ℚ(√−d) embeds in every field M of characteristic zero
that contains a primitive d-th root of unity (quadratic Gauss sum). -/
def nonempty_algHom_of_isPrimitiveRoot [Fact d.Prime] (hx : IsPrimitiveRoot x d) : QuadField d →ₐ[ℚ]
  M := embOfSqrt d (by rw [gaussSum_sq (MulChar.ne_one_iff.2 ⟨-1, _⟩) ((quadraticChar_isQuadratic
  _).comp (castRingHom _)) (zmodChar_primitive_of_primitive_root _ hx)] <;>
  simp [quadraticCharFun, exists_sq_eq_neg_one_iff, h.1])

instance instIsQuadraticExtensionRatSubtypeComplexMemIntermediateField : IsQuadraticExtension ℚ (QuadField d) := ⟨finrank_K d⟩

instance instIsCMFieldSubtypeComplexMemIntermediateFieldRat : IsCMField (QuadField d) := .ofCMExtension ℚ _

/-- For d ≡ 3 mod 4, the algebraic integer (1 + √−d)/2 of K = ℚ(√−d). -/
def c₀ : 𝓞 (QuadField d) := ⟨(1 + sqrtNegD d) / 2, X ^ 2 - X + (d.succ / 4).cast, by monicity!,
  by simp; grind [sqrtNegD_sq]⟩

@[simp] lemma coe_c₀ : c₀ d = (1 + sqrtNegD d) / 2 := rfl

end QuadField
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.CM.Sigma.CurveTheta
attribute [-instance] _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

-- Elaborated asynchronously, as in the release's build: synchronously (the verifier's default)
-- a proof below fails.
set_option Elab.async true

namespace GRHLean
open GRHLean

/-! Known result: sigma and theta functions of a lattice, addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.

Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
Lib.CM.FormalGroup.FormalHeight).

This file: Weierstrass functions cover the cubic; sigma doubling; zeros and derivative of ℘'. Taylor
series, normalised CM lattice, theta function and coordinates at a 2-torsion origin. Generator of
the imaginary quadratic integer ring; stability under conjugation. Lattice invariants via E4, E6,
discriminant; uniformisation of elliptic curves. CM lattices correspond to scaled fractional ideals;
existence and area formula. Theta function shifted by a two-torsion point: cubic, addition,
doubling, multiplier. -/

noncomputable section

open _root_.Set _root_.Complex _root_.ComplexConjugate _root_.EisensteinSeries _root_.FractionalIdeal _root_.GRHLean.QuadField
  _root_.ModularForm _root_.ModularFormClass _root_.Module _root_.NeZero _root_.NumberField _root_.GRHLean.PeriodPair _root_.PeriodPair _root_.Submodule _root_.UpperHalfPlane
  _root_.nonZeroDivisors _root_.Module.Basis

open scoped _root_.Real

variable (L) {z} (hz : z ∉ PeriodPair.lattice L) (d : ℕ)

include hz

@[fun_prop] lemma analyticAt_℘ : AnalyticAt ℂ ℘[L] z := L.analyticOnNhd_weierstrassP z hz

@[fun_prop] lemma analyticAt_℘' : AnalyticAt ℂ ℘'[L] z := L.analyticOnNhd_derivWeierstrassP z hz

/-- The linear form ∑ c_i z_i, as a power series in the variables z_i. -/
def linearSeries {ι R} [Fintype ι] [CommSemiring R] (c : ι → R) : MvPowerSeries ι R := ∑ i,
  c i • .X i

attribute [-simp] map_zero

namespace CMLattice

attribute [local simp] exp_add
  exp_neg exp_sub deriv_comp_add_const fieldEq sigmaSign

attribute [local grind! .] ofReal_ne_zero derivWeierstrassP_sq

attribute [-simp] map_mul

end CMLattice
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.CM.Sigma.PadicSeriesDefs
attribute [-instance] _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Supporting lemmas (textbook or folklore).

Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
(known result; see Lib.CM.Sigma.CurveTheta).

This file: Sections of degree m on the curve: division and spanning monomials. Taylor series at 0 of
analytic functions: ring laws and injectivity. Ring of integers of C_p and inclusion of integral
power series. -/

open _root_.Complex _root_.Nat _root_.AnalyticAt _root_.ComplexConjugate _root_.GRHLean.Finset _root_.Finset _root_.Function _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.Submodule

variable {d}
  (x : ℕ × ℕ × ℕ)
  {f g : ℂ → ℂ}
  {p : ℕ}
  [Fact p.Prime]
  {σ : Type}

/-- The degree a + 2b + 3c of a triple (a, b, c): the degree of the monomial θ^a·σ^{2b}·G^c
(`CMLattice.monomialSection`) as a section. -/
@[simp] abbrev CMLattice.monomialDeg := x.1 + x.2.1 * 2 + x.2.2 * 3

attribute [fun_prop] Differentiable.analyticAt

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.CyclotomicCharacter
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Basic properties of decomposition groups, inertia groups and Frobenius elements.
Cyclotomic characters: values on Frobenius and inertia; continuity, surjectivity. -/

open _root_.Function _root_.HasEnoughRootsOfUnity _root_.IntermediateField _root_.IsCyclotomicExtension _root_.MonoidHom _root_.NeZero
  _root_.PadicInt _root_.GRHLean.Subgroup _root_.Subgroup _root_.Units _root_.ZMod _root_.rootsOfUnity

attribute [local simp↓] mul_smul 

variable {Γ Ω} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} {σ : Γ} {K}
  [Field K] [Algebra K Ω] [TopologicalSpace Γ] [IsProGalois Γ K Ω] (x : Ω) {N : ℕ} {x y : Ω}

variable {Γ Ω : Type*}
  [Group Γ]
  [Field Ω]
  [MulSemiringAction Γ Ω]
  {N q : ℕ}
  {σ g : Γ}
  {A : ValuationSubring Ω}
  (hN : A N = 1)
  {ζ : Ω}
  [IsAlgClosed Ω]
  [CharZero Ω]
  [NeZero N]
  {a M : ℕ}
  [NeZero M]
  {l : ℕ}
  [Fact (Nat.Prime l)]
  {Γ' Ω'}
  [Group Γ']
  [Field Ω']
  [MulSemiringAction Γ' Ω']
  [IsAlgClosed Ω']
  [CharZero Ω']
  {j : Ω →+* Ω'}
  {g' : Γ'}
  {K : Type*}
  [Field K]

lemma cycCharMod_spec (g : Γ) (h : ζ ^ N = 1) : g • ζ = ζ ^ (cycCharMod Ω N g).1.val :=
  modularCyclotomicCharacter.spec Ω _ _ (mkOfPowEq ζ h).2 ▸ rfl

lemma cycCharMod_eq_of_isPrimitiveRoot (h : IsPrimitiveRoot ζ N) (e : g • ζ = ζ ^ a) :
  (cycCharMod Ω N g).1 = a := val_injective
  N (by grind [h.pow_inj, cycCharMod_spec, pow_eq_pow_mod, val_natCast, h.1])

lemma cycCharMod_eq_iff : (cycCharMod Ω N g).1 = a ↔ ∀ ζ : Ω, ζ ^ N = 1 → g • ζ = ζ ^ a := by
  grind [→ cycCharMod_spec g, pow_eq_pow_mod, val_natCast, @prim Ω,
    cycCharMod_eq_of_isPrimitiveRoot, IsPrimitiveRoot]

variable (l)

instance isOpen_ker_cycCharMod [Algebra K Ω] [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] :
    Fact (cycCharMod (Γ := Γ) Ω N).ker.IsOpen := ⟨isOpen_mono
  (fun _ ↦ by simpa using cycCharMod_eq_of_isPrimitiveRoot (a := 1) prim.choose_spec) (G.6 _)⟩

variable (Ω N)

/-- The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois group of
ℚ(ζ_N). -/
noncomputable abbrev cycloGalGroup : Subgroup Gal(_root_.GRHLean.Ω/ℚ) := (cycCharMod _root_.GRHLean.Ω N).ker

/-- The cyclotomic field ℚ(ζ_N) inside ℚ̄, defined as the fixed field of `cycloGalGroup` N. -/
noncomputable abbrev cycloField := fixedFieldOf (cycloGalGroup N)

instance instIsCyclotomicExtensionSingletonNatSetRatSubtypeΩMemIntermediateFieldCycloField : IsCyclotomicExtension {N} ℚ (cycloField N) := by
  rw [cycloField, (_ : cycloGalGroup N = _), fixedFieldOf_fixingSubgroup]
  apply isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot; simp [prim]; ext
  erw [mem_fixingSubgroup_iff, forall_mem_adjoin_smul_eq_self_iff]
  simpa [ne] using! cycCharMod_eq_iff (a := 1)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.GreenbergWiles.ExtendCharacter
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Herbrand-type index; counting equivariant maps from a lattice to a projective module.
Tate's index formula for the Herbrand quotient of a prime-order action. -/

open _root_.Module _root_.Nat _root_.Submodule _root_.GRHLean.AddSubgroup _root_.AddSubgroup Fint _root_.Function _root_.GRHLean.LinearMap _root_.LinearMap _root_.GRHLean.Matrix _root_.Matrix _root_.MonoidAlgebra _root_.Representation

attribute [-simp] map_inv

attribute [local simp] toMatrix_apply Matrix.sum_apply bot_inf_eq finrank_quotient_eq_of_le_torsion

variable {l : ℕ} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →ₗ[ℤ] B)
  (g : B →ₗ[ℤ] C)

/-- For a linear map f : A → B, the rational number #coker f / #ker f; it is 0 if either group
is infinite. -/
noncomputable def cokerKerIndex : ℚ := Nat.card (B ⧸ f.range) / Nat.card f.ker

open _root_.Module.End _root_.Function.End _root_.Polynomial _root_.LinearMap.GeneralLinearGroup _root_.Matrix.GeneralLinearGroup _root_.IsCyclotomicExtension _root_.QuotientGroup

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.HeckeCharacter.CharacterDefs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Unitary Hecke characters, characters of U(1), base change, weight and tame part. -/

noncomputable section


variable (E : Type*) [Field E] [CMType E] (G) [Monoid G]
  [TopologicalSpace G]

@[simp] lemma circleChar_inv_apply (χ : G →ₜ* Circle) x : χ⁻¹ x = (χ x)⁻¹ := rfl

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.Bruhat.EichlerMaps
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
(known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Hermitian form, Eichler transformations are isometries; leading minors invariant under
unitriangular groups. -/

open _root_.Fin _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix

variable {A} [CommRing A] [StarRing A] {n} [Fintype n] (J : Matrix n n A) (x u : n → A) (ς : A)

/-- The matrix of the Eichler map v ↦ v + h(u, v)x − h(x, v)(u + ςx), where h is the form of J. -/
noncomputable def eichlerMap := 1 + vecMulVec x (star u ᵥ* J) - vecMulVec (u + ς • x) (star x ᵥ* J)

attribute [local simp] dotProduct_mulVec ext_iff_mulVec mulVec_sub star_vecMul vecMulVec_mulVec
  eichlerMap funext_iff

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
(known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).

Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic vectors
(known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

This file: Parameters, lowest K-type, Flensted-Jensen integral, coefficient, degree and kernel for
U(p,q). Holomorphic functions of weight u on G·B, highest coefficient, dominance, torus.
gl_n-modules, unitarisable Banach representations, derivatives, K-highest vectors, Casimir elements,
root cone. -/

noncomputable section

open _root_.GRHLean.Finset _root_.Finset _root_.Int _root_.GRHLean.Matrix _root_.Matrix _root_.Module _root_.ComplexConjugate _root_.Equiv _root_.Fintype

variable {n : Type} [Fintype n] (J : Matrix n n ℂ) (l : n → ℤ) {ε : n → ℤˣ}

/-- The vector with i-th entry #{j : r(i,j), l_j < l_i} − #{j : r(i,j), l_i < l_j}: the sum of
the roots selected by r that are positive for l. -/
def twoRho r [DecidableRel r] i := (#{j | r i j ∧ l j < l i} - #{j | r i j ∧ l i < l j} : ℤ)

/-- For a relation r on indices, the continuous complex-linear map on matrices keeping entry
(i,j) when r(i,j) holds and replacing it by zero otherwise. -/
@[simp] def entryMask r [DecidableRel r] := (⟨⟨(of fun i j ↦ if r i j then · i j
  else 0), by aesop⟩, by aesop⟩ : Matrix n n ℂ →ₗ[ℂ] _).toContinuousLinearMap

variable {α β}
  [Fintype α]
  [Fintype β]
  (a : α → ℤˣ)
  {b : β → ℤˣ}

/-- The number of indices i with sign a_i = −1. -/
@[local simp] def negCount := card {x // a x = -1}

@[simp] lemma negCount_sumElim : negCount (a ⊕ᵥ b) = negCount a + negCount b :=
  (card_congr subtypeSum).trans card_sum

@[simp] lemma negCount_one_and_neg_one : negCount (1 : α → ℤˣ) = 0 ∧ negCount (-1 : α → _) =
  card α := by simp

/-- For an integer vector w and a complex square matrix b, the product over i of the diagonal
entries b_ii raised to the power w_i. -/
def diagChar (w : n → ℤ) (b : Matrix n n ℂ) := ∏ i, b i i ^ w i

/-- The matrix b is invertible and upper triangular for the order o: b_ij = 0 whenever o_j <
o_i. -/
def IsBorelMatrix (o : n → ℤ) (b : Matrix n n ℂ) := b.BlockTriangular o ∧ b.det ≠ 0

/-- The weight w is K-dominant for the order o: w_j ≤ w_i whenever ε_i = ε_j and o_i < o_j. -/
def IsKDominant (ε : n → ℤˣ) (o w : n → ℤ) := ∀ i j, ε i = ε j → o i < o j → w j ≤ w i

/-- The condition on signs ε, integer vector w and natural number γ that w_i + γ ≤ w_j whenever
ε_i = +1 and ε_j = −1. -/
def HasHolGap (ε : n → ℤˣ) (w : n → ℤ) (γ : ℕ) := ∀ i j, ε i = 1 → ε j = -1 → w i + γ ≤ w j

open _root_.Matrix.Norms.L2Operator

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Measure.HaarModulus
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.conjugate_ne_self _root_.GRHLean.entryMask
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of measure and integration (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

This file: Haar measure push-forwards, modulus versus index, modulus of GL_n equals modulus of
determinant. -/

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.Pointwise _root_.ENNReal _root_.Function _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup


variable {n R A B Z G} [Fintype n] [Group Z] [MeasurableSpace Z] [MeasurableMul Z] [Group G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribMulAction G A]
  [ContinuousConstSMul G A] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [PolishSpace A]

@[to_additive] lemma measure_le_of_div_mem {ζ} [IsMulRightInvariant ζ] {E K :
  Set Z} (h : ∀ y ∈ E, ∃ g,
  ∀ z ∈ E, z / g ∈ K) : ζ E ≤ ζ K := E.eq_empty_or_nonempty.elim (by aesop) (·.elim h |>.elim
  fun _ ↦ ((measurePreserving_div_right ..).measure_preimage_le _).trans' ∘ ζ.mono)

/-- For μ bi-invariant on Z, η left invariant on G, π: Z → G a measurable homomorphism, O ⊂ Z
measurable, each h having a preimage that preserves O on both sides: η(K)·π_*(μ|O) = μ(π⁻¹K ∩ O)·η⁻,
η⁻ the inverted measure, and this measure is left invariant. -/
@[to_additive] lemma map_restrict_haar_eq [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] μ [SFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] η [SFinite η] (π : Z →* G) {O K C}
  [η.IsMulLeftInvariant] (c : Measurable π) (o : MeasurableSet O) (s : ∀ h, ∃ g, (∀ x, (g * x ∈ O
  ↔ x ∈ O) ∧ (x * g ∈ O ↔ x ∈ O)) ∧ π g = h) (k : MeasurableSet K) (e : π ⁻¹' K ∩ O = C) :
  η K • (μ.restrict O).map π = μ C • η.inv ∧ (μ C • η.inv).IsMulLeftInvariant := by
  choose g s using s
  have := (forall_measure_preimage_mul_iff ((μ.restrict O).map π)).1 fun a A m ↦ by
    simpa [measurable_const_mul a m, inter_def, *] using measure_preimage_mul μ (g a) (π ⁻¹' A ∩ O)
  exact (fun E ↦ ⟨E, E ▸ inferInstance⟩) (ext_of_lintegral _ (by simp +contextual (disch :=
    measurability) [↓smul_eq_mul, ↓measure_mul_lintegral_eq, inv_def, lintegral_map, ← e, inter_def,
    fun b ↦ by simpa [inter_def, ← e, s] using measure_preimage_mul_right μ (g b) C]))

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.PeriodRings.CpIntegers
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.conjugate_ne_self _root_.GRHLean.entryMask
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: C_p, its integers, isometric Galois action; functoriality of tilt, untilt and Fontaine's
θ. -/

open _root_.Ideal _root_.Metric _root_.NeZero _root_.PadicComplex _root_.Perfection _root_.ValuationRing _root_.Valued _root_.UniformSpace.Completion

attribute [-simp] IsUnit.dvd RCLike.norm_natCast

variable {p : ℕ} [Fact p.Prime] {R R' : Type} [CommRing R] [CommRing R'] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : R')] (f : R →+* R') (x : PreTilt R p)

variable [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : R')}) R']

variable [IsDomain R] [ValuationRing R]

@[simp] lemma mem_OC {x} : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by simp [norm_eq_norm, Valuation.norm_def]; rfl

end GRHLean
end

section
-- module Solutions.GRHLean.New.Data.Different
attribute [-instance] _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.entryMask _root_.GRHLean.mem_OC
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
places, Galois elements and residue classes; counts of all infinite places of E and of those
congruent to 1 modulo N₀. Permutation of infinite
places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size. -/

noncomputable section

section

open _root_.NumberField _root_.Polynomial _root_.IsCyclotomicExtension _root_.jacobiSym _root_.NumberField.InfinitePlace _root_.GRHLean.IsAlgClosed _root_.IsAlgClosed _root_.Polynomial.cyclotomic
  _root_.NeZero _root_.IsMulCommutative

namespace Parameters

variable (P : Parameters) (s) {p : ℕ}

attribute [local grind] _root_.GRHLean.Parameters
attribute [local grind! .] _root_.GRHLean.Parameters.instHeegD
/-- Every prime p dividing N₁ divides (d + 1)/4, the norm of (1 + √−d)/2. -/
lemma dvd_norm_c₀ {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : p ∣ (P.d + 1) / 4 := (hp.dvd_or_dvd
  (m := 2 ^ 3) (.trans (by grind [hp.dvd_mul, hp.dvd_of_dvd_pow, dvd_trans, towerDeg]) (P.5.1.trans
  ⟨1, by grind [PrimeSevenModEight]⟩))).elim (by grind [hp.dvd_of_dvd_pow ·, dvd_trans,
  PrimeSevenModEight]) id

/-- Every prime p dividing N₁ = 3^c 2^s N₀ has χ_K(p) = (p/d) = 1, so it splits in K = ℚ(√−d). -/
lemma chiK_eq_one_of_dvd {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : chiK P.d p = 1 := by
  rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym, mod_right', (Nat.mod_eq_sub_iff one_pos _).2,
    ← one_left (4 * p - 1), ← mod_left' (Int.add_emod_right 1 _)] <;>
    grind [hp.pos, Nat.mul_dvd_of_dvd_div, dvd_norm_c₀, =_ div_four_left, PrimeSevenModEight]

/-- The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. -/
abbrev K := QuadField P.d

/-- The natural number M_ω = (N₀d)^(s+6); it is the order of the residue characters ω_w at the
chosen places. -/
def Mω := (P.N₀ * P.d) ^ (s + 6) deriving NeZero

lemma coprime_N₁_d : (P.N₁ s).Coprime P.d :=
  (P.4.coprime_iff_not_dvd.2 ((P.chiK_eq_one_of_dvd P.4).mt (by simp [chiK]))).symm

/-- The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order N₁ =
3^c 2^s N₀. -/
def E := CyclotomicField (P.N₁ s) P.K deriving Field, Algebra P.K, NumberField

/-- The infinite places of the field E = K(ζ) of exponent s; they carry the group structure of
Gal(E/K) (`Parameters.galOfPlace`). -/
protected abbrev Φ := InfinitePlace (P.E s)

instance instIsCyclotomicExtensionSingletonNatSetN₁SubtypeComplexMemIntermediateFieldRatKE : IsCyclotomicExtension {P.N₁ s} P.K (P.E s) := CyclotomicField.isCyclotomicExtension ..

/-- The N₁-th cyclotomic polynomial is irreducible over K = ℚ(√−d). -/
lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.N₁ s) P.K) := let M := cycloField P.d
  have hζ := zeta_spec (P.N₁ s) M (CyclotomicField (P.N₁ s) M)
  (monic ..).irreducible_of_irreducible_map
    (QuadField.nonempty_algHom_of_isPrimitiveRoot _ (zeta_spec _ ℚ M)).1 _ (by simpa using ((
    associated_of_dvd_of_natDegree_le (minpoly.dvd _ _ (aeval_zeta ..)) (monic ..).ne_zero (by
    simpa [← Module.finrank_mul_finrank ℚ M, (hζ.powerBasis _).finrank, ↓Rat.finrank P.d, pos,
    natDegree_cyclotomic] using
      totient_mul_totient_le_finrank _ _ (coprime_N₁_d ..) hζ ((zeta_spec _ ℚ M).map_of_injective
    (algebraMap ..).injective))).irreducible (minpoly.irreducible (.of_finite ..))))

/-- A chosen ℚ-algebra embedding of E = K(ζ), ζ of order N₁, into the cyclotomic field
ℚ(ζ_{N₁d}). -/
def toCycloField {P s} : E P s →ₐ[ℚ] cycloField (P.N₁ s * P.d) :=
  have hζ := zeta_spec (P.N₁ s * _) ℚ (cycloField (P.N₁ s * P.d))
  let := (QuadField.nonempty_algHom_of_isPrimitiveRoot P.d (hζ.pow one_le rfl)).toAlgebra
  (SplittingField.lift _ (by simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le
    (mul_comm ..))])).toRatAlgHom

instance instIsAbelianGaloisRatE : IsAbelianGalois ℚ (P.E s) := (isAbelianGalois {P.N₁ s * P.d} ..).of_algHom toCycloField

instance instIsAbelianGaloisSubtypeComplexMemIntermediateFieldRatKE : IsAbelianGalois P.K (P.E s) := .tower_top ℚ ..

instance instIsTotallyComplexE : IsTotallyComplex (P.E s) := isTotallyComplex_of_algebra P.K _

lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ} (h : InfinitePlace.mk φ.1 = .mk ψ.1) : φ = ψ :=
  (mk_eq_iff.1 h).elim (by grind [AlgHom]) (by simpa using congr($(·).comp (algebraMap P.K _)))

/-- `Gal(E/K)` acts simply transitively on the infinite places. -/
instance instCommGroupΦ : CommGroup (P.Φ s) := (Equiv.ofBijective (fun g : Gal(P.E s/P.K) ↦
  InfinitePlace.mk (lift.comp g.toAlgHom).1) ⟨fun _ _ h ↦ AlgEquiv.ext (lift.injective
  congr($(P.algHom_eq_of_mk_eq s h) ·)), fun _ ↦ (exists_smul_eq_of_comap_eq (w := .mk lift.1)
  (by subsingleton)).elim (⟨·⁻¹, ·⟩)⟩).symm.commGroup

/-- The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K): the place named
by a goes to the automorphism ζ ↦ ζ^a. -/
def galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _

/-- The group isomorphism from the group Φ of infinite places of E to (ℤ/N₁)^×: the
identification Φ = Gal(E/K) (`Parameters.galOfPlace`) followed by the cyclotomic character. -/
def placeMulEquiv := (P.galOfPlace s).trans (autEquivPow _ (P.irreducible_cyclotomic s))

/-- The infinite place of E named by the class of the integer ν modulo N₁ if ν is prime to N₁,
and the identity place otherwise. -/
def placeOfInt ν := if h : IsUnit (Int.cast ν) then (P.placeMulEquiv s).symm h.unit else 1

/-- A chosen primitive N₁-th root of unity ζ in E. -/
def ζ := zeta (P.N₁ s) P.K (P.E s)

/-- The embeddings over `K`. -/
instance instCMTypeE : CMType (P.E s) :=
  {Φ v := (lift.comp (P.galOfPlace s v).toAlgHom).1, mk_Φ := (galOfPlace ..).left_inv}

@[simp] lemma phi_algebraMap v x : Φ v (algebraMap P.K (P.E s) x) = x := by simp [Φ]

end Parameters

open _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.IsCoprime _root_.ZMod

variable {P : Parameters} {s} {ν : ℤ}

attribute [local grind] _root_.GRHLean.Parameters
/-- The chosen element ζ of E is a primitive root of unity of order N₁ = 3^c 2^s N₀, where 3^c
2^s = `towerDeg` s. -/
lemma Parameters.isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.N₁ s) :=
  IsCyclotomicExtension.zeta_spec ..

lemma Parameters.placeOfInt_pow i : P.placeOfInt s ν ^ i =
  P.placeOfInt s (ν ^ i) := by cases i <;> simp [placeOfInt, ← map_pow]; rfl

end

variable {P s} {y : Parameters.E P s}

namespace Parameters

open _root_.Ideal _root_.GRHLean.Finset _root_.Finset _root_.IntermediateField _root_.IsCyclotomicExtension _root_.NumberField _root_.Polynomial _root_.Algebra _root_.Ideal.Algebra
  _root_.NumberField.InfinitePlace _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.NeZero _root_.GRHLean.QuadField _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap
variable {P s : _} {z : 𝓞 (E P s)}

/-- The chosen primitive N₁-th root of unity of E, regarded as an element of the ring of
integers of E. -/
abbrev zetaInt P s := (@isPrimitiveRoot_zeta P s).toInteger

@[simp] lemma coe_zetaInt : P.zetaInt s = P.ζ s := rfl

lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.N₁ s) :=
  isPrimitiveRoot_zeta.toInteger_isPrimitiveRoot

attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat prod_pow prod_nonneg

end Parameters
end

end GRHLean
end


