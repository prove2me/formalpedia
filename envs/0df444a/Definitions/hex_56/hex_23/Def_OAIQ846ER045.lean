-- Prove2me | Definitions.hex_56.hex_23.Def_OAIQ846ER045
-- name    : OAIQ846ER045
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:43:08.322482+00:00
-- url     : https://prove2.me/theorems/562377a3-1a66-5be3-a5f4-d5a26690bb50
-- title:
--   Definitions bundle OAIQ846ER045 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 469 declarations of OpenAI's Lean: 190 definitions, 41 inductive types or structures, 24 instances and 214 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Arith.CFT.Kummer.homValue`, `OAI.NumberTheory.Transcendence.Arith.CFT.Kummer.symbol`, `OAI.NumberTheory.Transcendence.Arith.ConjFrob`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.idealOfBox`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.log`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.ordHom`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.radius`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.relE`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.relF`, `OAI.NumberTheory.Transcendence.Arith.FiniteLevelAt`, `OAI.NumberTheory.Transcendence.Arith.Local.PlaceIdentification`, `OAI.NumberTheory.Transcendence.Arith.Local.ResidueGal`, `OAI.NumberTheory.Transcendence.Arith.Local.instNontriviallyNormedFieldSubtypeMemIntermediateField_solutions`, `OAI.NumberTheory.Transcendence.Arith.Local.resDeg`, `OAI.NumberTheory.Transcendence.Arith.Local.residueAction`, `OAI.NumberTheory.Transcendence.Arith.Local.residueImage`, `OAI.NumberTheory.Transcendence.Arith.Local.residueImageEquiv`, `OAI.NumberTheory.Transcendence.Arith.Local.unram`, `OAI.NumberTheory.Transcendence.Arith.PPlace.exp`, `OAI.NumberTheory.Transcendence.Arith.PPlace.log`, `OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd`, `OAI.NumberTheory.Transcendence.Arith.PPlace.rationalPrime`, `OAI.NumberTheory.Transcendence.Arith.Place.Infinity.localTrace`, `OAI.NumberTheory.Transcendence.Arith.Place.psi`, `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic.fiberEquiv`, `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic.normReal`, `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic.x`, `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.ones`, `OAI.NumberTheory.Transcendence.Arith.SIntegers`, `OAI.NumberTheory.Transcendence.Arith.SUnits`, `OAI.NumberTheory.Transcendence.Arith.SUnits.emptyEquiv`, `OAI.NumberTheory.Transcendence.Arith.SUnits.equivUnits`, `OAI.NumberTheory.Transcendence.Arith.SUnits.equivUnitsOf`, `OAI.NumberTheory.Transcendence.Arith.SUnits.map`, `OAI.NumberTheory.Transcendence.Arith.SUnits.norm`, `OAI.NumberTheory.Transcendence.Arith.Thesis.Congruent`, `OAI.NumberTheory.Transcendence.Arith.Thesis.psiFin`, `OAI.NumberTheory.Transcendence.Arith.decompGroup`, `OAI.NumberTheory.Transcendence.Artin.Brauer.Below` and 191 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arith_Adele_Defs`, `Transcendence_Arith_Adele_Ray`, `Transcendence_Arith_Artin_AnalyticDedekind`, `Transcendence_Arith_Artin_BaseChange`, `Transcendence_Arith_Artin_Basic`, `Transcendence_Arith_Artin_Blocks`, `Transcendence_Arith_Artin_BrauerClifford`, `Transcendence_Arith_Artin_BrauerGlue`, `Transcendence_Arith_Artin_BrauerNilpotent`, `Transcendence_Arith_Artin_BrauerPush`, `Transcendence_Arith_Artin_BrauerRelation`, `Transcendence_Arith_Artin_BrauerRelative`, `Transcendence_Arith_Artin_BrauerSupport`, `Transcendence_Arith_Artin_Character`, `Transcendence_Arith_Artin_Coind`, `Transcendence_Arith_Artin_Complex`, `Transcendence_Arith_Artin_Decompose`, `Transcendence_Arith_Artin_Euler`, `Transcendence_Arith_Artin_GaloisAPI`, `Transcendence_Arith_Artin_Hom`, `Transcendence_Arith_Artin_HomBaseChange`, `Transcendence_Arith_Artin_Open`, `Transcendence_Arith_Artin_Rank`, `Transcendence_Arith_Artin_Scalars`, `Transcendence_Arith_Artin_Semisimple`, `Transcendence_Arith_Artin_Span`, `Transcendence_Arith_CFT_Kummer`, `Transcendence_Arith_GalLift`, `Transcendence_Arith_Gauge_NF`, `Transcendence_Arith_Local_Action`, `Transcendence_Arith_Local_Adic`, `Transcendence_Arith_Local_Basic`, `Transcendence_Arith_Local_Coverage`, `Transcendence_Arith_Local_Defs`, `Transcendence_Arith_Local_FiniteLevelSpec`, `Transcendence_Arith_Local_Frob`, `Transcendence_Arith_Local_GalLift`, `Transcendence_Arith_Local_ModCyc`, `Transcendence_Arith_Local_Pointed`, `Transcendence_Arith_Local_PointedFrob`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Log`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Relative`, `Transcendence_Arith_Place_Value`, `Transcendence_Arith_Prime_PrimeIdeal`, `Transcendence_Arith_SUnit`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Thesis_Global`, `Transcendence_Arith_Thesis_Integration`, `Transcendence_Arith_Thesis_Local`, `Transcendence_PadicLogarithms_Log_Basic`, `Transcendence_PeriodRelations_Frobenius_Chebotarev_CyclicPreimages`, `Transcendence_PeriodRelations_Score_Basic`, `Transcendence_Schanuel_Cube_Displacement`, `Transcendence_Schanuel_Cube_Grid`, `Transcendence_Schanuel_Cube_Scaffold`, `Transcendence_Schanuel_TensorHeight_Signs`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Schanuel_ThermalPrice_Defs`, `Transcendence_Shared_ModCyc`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DSLArithmetic`, `Transcendence_Tensor_Diagonal_DSLLift`, `Transcendence_Tensor_Diagonal_DSLLogic`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskCable`, `Transcendence_Tensor_Diagonal_Final`, `Transcendence_Tensor_Diagonal_GrammarKnit`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_GrammarReplace`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_GrammarSpec`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_Host`, `Transcendence_Tensor_Diagonal_PatchLocal`, `Transcendence_Tensor_Diagonal_PatchSpec`, `Transcendence_Tensor_Diagonal_PhaseABus`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseALoomHost`, `Transcendence_Tensor_Diagonal_PhaseAWeave`, `Transcendence_Tensor_Diagonal_SeparatorGraded`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Diagonal_SoupFast`.
--
--   **Imports.** It imports the bundles `OAIQ846ER002` and `OAIQ846ER044` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ846ER009`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Definitions.hex_27.hex_ee.Def_OAIQ846ER002
import Definitions.hex_59.hex_70.Def_OAIQ846ER044

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local fields: standard instances

Our valued fields are always normed fields (rank-one), avoiding ambiguity in the choice of
valuation. `integers` is the valuation subring of elements of norm at most one; in any
extension of normed fields the valuation rings are canonically algebras.

Conventions:

* **Open `OAI.NumberTheory.Transcendence.Arith.Local` to activate scoped instances**, e.g. automatic
  `IsScalarTower ℚ_[p] _ _`, `NontriviallyNormedField` and `ProperSpace` on intermediate
  fields (the latter for finite extensions), finite dimensionality over `ℚ_[p]` from
  `ProperSpace`.
* In `ℂ_[p]`, opening this namespace fixes Mathlib's diamond on `SMul ℚ`, taking
  the instance from the canonical `Algebra ℚ`. This is **not** defeq to the SMul instance
  from completion. Don't add a `UniformContinuousConstSMul ℚ (Qpbar p)` global instance
  (would enable a conflicting completion module). Also note Mathlib selects `Algebra ℤ`
  (resp. ℕ) on `ℂ_[p]` which agrees in SMul but not algebraMap by definitional equality
  with `Ring.toIntAlgebra` (resp. the analogous instance).
* Whenever a `ℤ_[p]`-algebra structure on a `ℚ_[p]`-algebra A is needed, prefer
  accepting `[Algebra ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]`. This avoids some
  instance diamonds. These are automatic for `Qpbar p`, `ℂ_[p]` and intermediate
  fields. For `Algebra ℤ_[p] (integers A)` these extra instances on A aren't needed.
* For `Algebra` diamonds on intermediate fields, see also
  `attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

variable (p : ℕ) [Fact p.Prime]

/-! ### Field instances -/

section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)

scoped instance instNontriviallyNormedFieldSubtypeMemIntermediateField_solutions : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩

end IntermediateField

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

instance instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)

section Proper

open scoped NormedField

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2

instance instIsDiscreteValuationRingSubtypeMemValuationSubringIntegers : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1

instance instFiniteRes : Finite (res F) := (proper_arithmetic F).2

end Proper

/-! ### Algebras on valuation rings -/

section Algebras
variable [NormedAlgebra K L]

theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)

instance instIsLocalHomSubtypeMemValuationSubringIntegersRingHomAlgebraMap : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩

instance instIsBoundedSMulSubtypeMemValuationSubringIntegers : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)

instance instIsBoundedSMulSubtypeMemValuationSubringIntegers_1 : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y

instance instIsTorsionFreeSubtypeMemValuationSubringIntegers : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))

variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]

instance instIsScalarTowerSubtypeMemValuationSubringIntegers : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)

instance instIsScalarTowerSubtypeMemValuationSubringIntegers_1 : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))

end Algebras

/-! ### The p-adic integers -/

section Padic

variable [NormedAlgebra ℚ_[p] K]

instance instIsBoundedSMulPadicIntSubtypeMemValuationSubringIntegers : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)

instance instIsTorsionFreePadicIntSubtypeMemValuationSubringIntegers : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))

end Padic

/-! ### Functoriality -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)

open Filter

lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

end Place

instance instFintypePPlace : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

variable {p}

instance instNonempty : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

/-- Local radius of a fractional ideal: the maximum absolute value it attains. -/
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := ite_eq_left rfl
  map_one' := by rw [ite_eq_right one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']

/-- Fractional ideal of a box. The input should have finite support. -/
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adeles and ideles

Standard objects for a number field. We use a unified index `Place K` so that
we can use `RestrictedProduct` directly; both finite and infinite places run
through exactly once. Each completion has exactly the standard topology;
we work with our normalized norm, which extends the norm below.
`Adele` is defined directly as the usual restricted product (and differs in
implementation from Mathlib's `NumberField.AdeleRing`, which treats the
infinite places separately).
`Idele` is the restricted product, and equivalent as a topological group to
the units of the adeles, with Mathlib's unit topology.

Diagonals: `algebraMap` and `Idele.diag`. Single-place injections: `single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Place

variable (v : Place K)

instance instFactForallIsOpenCompletionCoeSubringSubring : Fact (∀ v : Place K, IsOpen (v.subring : Set v.Completion)) :=
  ⟨isOpen_subring⟩

end Place

namespace Idele

variable (v : Place K)

lemma diag_injective : Function.Injective (diag (K := K)) :=
  fun _ _ h => Units.ext ((algebraMap K (Adele K)).injective
    (congrArg toAdele h))

lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Idele K) (w : Place K) :
    (∏ i ∈ s, f i) w = ∏ i ∈ s, f i w :=
  map_prod (eval w) f s

lemma eventually_mem (x : Idele K) : ∀ᶠ v in cofinite, x v ∈ v.subgroup := x.2

end Idele

/-! ### Topology -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Relative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative places, orders, local norms -/

section
noncomputable section

open NumberField Function Filter

namespace OAI.NumberTheory.Transcendence.Arith


variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

namespace FinPlace

def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)

def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)

end FinPlace

namespace FinPlace
open Place
variable (v : FinPlace K)

def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_SUnit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

@[expose] def SIntegers : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x

variable {K S}

lemma mem_SIntegers {x : K} :
    x ∈ SIntegers K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1 :=
  Iff.rfl

lemma mem_SIntegers_empty {x : K} :
    x ∈ SIntegers K ∅ ↔ IsIntegral ℤ x := by
  simp [mem_SIntegers, FinPlace.isIntegral_iff]

lemma FinPlace.abv_nat_le_one' (v : FinPlace K) (d : ℕ) :
    v.abv d ≤ 1 := by
  simpa using v.abv_le_one d

lemma abv_SDenoms {v : FinPlace K} (hv : v.resPrime ∉ S) {d : ℕ} (h : d ∈ SDenoms S) :
    v.abv d = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    have ne : v.resPrime.val ≠ p.val := fun e => hv ((Subtype.ext e).symm ▸ hp)
    simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, map_mul, h₁, h₂, one_mul]

lemma exists_SDenominator (x : K) (hx : x ∈ SIntegers K S)
    (t : Finset (FinPlace K)) :
    ∃ d ∈ SDenoms S, ∀ v ∈ t, v.abv (d * x) ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v t _ ih =>
    obtain ⟨d, hd, hi⟩ := ih
    by_cases hle : v.abv (d * x) ≤ 1
    · exact ⟨d, hd, by simpa using And.intro hle hi⟩
    have hv : v.resPrime ∈ S := by
      by_contra h
      apply hle
      rw [map_mul, abv_SDenoms h hd, one_mul]
      exact hx v h
    have hpos := zero_lt_one.trans (not_le.mp hle)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) v.abv_resPrime_lt_one
    refine ⟨_, mul_mem (pow_mem (prime_mem_SDenoms hv) n) hd, fun w hw => ?_⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he, Nat.cast_pow, map_pow]
      exact ((lt_div_iff₀ hpos).mp hn).le
    · exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_nat_le_one' _)).trans (hi w he)

lemma mem_SIntegers_iff_exists {x : K} :
    x ∈ SIntegers K S ↔ ∃ d ∈ SDenoms S, IsIntegral ℤ (d * x) := by
  constructor
  · intro hx
    have hf : {v : FinPlace K | ¬v.abv x ≤ 1}.Finite :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one x)
    obtain ⟨d, hd, hi⟩ := exists_SDenominator x hx hf.toFinset
    refine ⟨d, hd, (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
    by_cases h : v.abv x ≤ 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans h
    · exact hi _ (hf.mem_toFinset.mpr h)
  · rintro ⟨d, hd, hi⟩ v hv
    simpa only [map_mul, abv_SDenoms hv hd, one_mul] using (FinPlace.isIntegral_iff _).mp hi v

variable {L : Type*} [Field L] [NumberField L]

lemma map_mem_SIntegers (i : K →+* L) (x : K) :
    i x ∈ SIntegers L S ↔ x ∈ SIntegers K S := by
  rw [mem_SIntegers_iff_exists, mem_SIntegers_iff_exists]
  refine exists_congr (fun d => and_congr Iff.rfl ?_)
  rw [← map_natCast i, ← map_mul]
  exact isIntegral_algHom_iff i.toIntAlgHom i.injective

lemma norm_mem_SIntegers (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : L} (h : x ∈ SIntegers L S) :
    Algebra.norm K x ∈ SIntegers K S := by
  obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp h
  refine mem_SIntegers_iff_exists.mpr ⟨_, pow_mem hd (Module.finrank K L), ?_⟩
  simpa only [map_mul, Algebra.norm_natCast, Nat.cast_pow] using Algebra.isIntegral_norm K hi

@[expose] def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]

lemma SUnits_mono {T : Set Nat.Primes} (h : S ⊆ T) : SUnits K S ≤ SUnits K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))

lemma mem_SUnits_iff {x : Kˣ} :
    x ∈ SUnits K S ↔ (x : K) ∈ SIntegers K S ∧ ((x⁻¹ : Kˣ) : K) ∈ SIntegers K S := by
  constructor
  · intro h
    have hi := (SUnits K S).inv_mem h
    exact ⟨fun v hv => (h v hv).le, fun v hv => (hi v hv).le⟩
  · rintro ⟨h,hi⟩ v hv
    refine le_antisymm (h v hv) ((inv_le_one₀ (v.abv.pos x.ne_zero)).mp ?_)
    simpa using hi v hv

lemma map_mem_SUnits (i : K →+* L) (x : Kˣ) :
    Units.map i.toMonoidHom x ∈ SUnits L S ↔ x ∈ SUnits K S := by
  rw [mem_SUnits_iff, mem_SUnits_iff]
  exact and_congr (map_mem_SIntegers i _) (map_mem_SIntegers i _)

lemma norm_mem_SUnits (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : Lˣ} (h : x ∈ SUnits L S) :
    Units.map (Algebra.norm K) x ∈ SUnits K S :=
  mem_SUnits_iff.mpr ⟨norm_mem_SIntegers K (mem_SUnits_iff.mp h).1,
    norm_mem_SIntegers K (mem_SUnits_iff.mp h).2⟩

namespace SUnits

lemma subgroup_eq_units (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S = A.units :=
  Subgroup.ext fun _ => mem_SUnits_iff.trans (and_congr (h _) (h _))

@[expose] def equivUnitsOf (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S ≃* Aˣ :=
  (MulEquiv.subgroupCongr (subgroup_eq_units A h)).trans A.unitsEquivUnitsType

@[expose] def equivUnits : SUnits K S ≃* (SIntegers K S)ˣ :=
  equivUnitsOf (SIntegers K S).toSubmonoid (fun _ => Iff.rfl)

@[expose] def emptyEquiv : SUnits K ∅ ≃* (𝓞 K)ˣ :=
  equivUnitsOf (integralClosure ℤ K).toSubmonoid (fun _ => mem_SIntegers_empty)

@[expose] def map (i : K →+* L) : SUnits K S →* SUnits L S :=
  ((Units.map i.toMonoidHom).comp (SUnits K S).subtype).codRestrict _
    (fun x => (map_mem_SUnits i _).mpr x.property)

@[expose] def norm (K : Type*) [Field K] [NumberField K] [Algebra K L] :
    SUnits L S →* SUnits K S :=
  ((Units.map (Algebra.norm K)).comp (SUnits L S).subtype).codRestrict _
    (fun x => norm_mem_SUnits K x.property)

end SUnits

end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ray
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boxes, S-units and generation

Boxes are a basis; open subgroups of the ideles have full-level tails.
Single-place generation; generation away from any finite set, mod the diagonal.
Finite S-ideles plus the diagonal will also generate when S is large enough;
we define the clearing condition here and prove its existence separately by
the finiteness of the ideal class group.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace RProd

open RestrictedProduct

variable {ι : Type*} {X : ι → Type*} {A : (i : ι) → Set (X i)}

variable [∀ i, TopologicalSpace (X i)] {U : (i : ι) → Set (X i)}
    {x : Πʳ i, [X i, A i]}

lemma mem_nhds_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, U i ∈ 𝓝 (x i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    pi U ∈ 𝓝 x := by
  obtain ⟨hc, S, hs, hx⟩ := (tendsto_iff ha).mp (tendsto_id (x := 𝓝 x))
  let T := S ∩ {i | A i ⊆ U i}
  have ht : Tᶜ.Finite := inter_mem hs he
  have hu : ∀ᶠ y in 𝓝 x, ∀ i ∈ Tᶜ, y i ∈ U i :=
    (eventually_all_finite ht).mpr fun i _ => hc i (hU i)
  filter_upwards [hx, hu] with y hy hu' i
  by_cases hi : i ∈ T
  · exact hi.2 (hy i hi.1)
  exact hu' i hi

lemma isOpen_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, IsOpen (U i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    IsOpen (pi U : Set (Πʳ i, [X i, A i])) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => mem_nhds_pi ha (fun i => (hU i).mem_nhds (hx i)) he

lemma isCompact_pi (ha : ∀ i, IsOpen (A i)) (hU : ∀ i, IsCompact (U i))
    (he : ∀ᶠ i in cofinite, U i ⊆ A i) :
    IsCompact (pi U : Set (Πʳ i, [X i, A i])) := by
  have (i : ι) : CompactSpace (U i) := isCompact_iff_compactSpace.mp (hU i)
  let f (y : Π i, U i) : Πʳ i, [X i, A i] :=
    ⟨fun i => y i, he.mono fun i hi => hi (y i).2⟩
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (tendsto_iff ha).mpr
      ⟨fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto _,
        _, he, .of_forall fun y i hi => hi (y i).2⟩
  have hr : Set.range f = pi U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, rfl⟩ i; exact (y i).2
    exact fun y hy => ⟨fun i => ⟨y i, hy i⟩, rfl⟩
  exact hr ▸ isCompact_range hc

end RProd

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_AnalyticDedekind
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dedekind zeta and ideals

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Filter
open scoped Topology

namespace Artin.Dedekind

variable (K : Type) [Field K] [NumberField K]

variable {s : ℂ}

open scoped Classical
variable {K}

def omitWeight (S : Finset (FinPlace K)) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then weight K s I else 0

end Artin.Dedekind

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BaseChange
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Scalar extension and permutation actions as Artin representations. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Artin
open TensorProduct Filter Topology

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin k G)

section

variable (L : Type) [Field L] [Algebra k L]

lemma baseChange_ρ (g : G) :
    (A.baseChange L).ρ g = LinearMap.baseChange L (A.ρ g) := rfl

end

end OAI.NumberTheory.Transcendence.Artin
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Elementary Artin representation lemmas

Here we include dimensions, irreducibles, equivariant maps,
the unit representation, and invariants. No compactness or
semisimplicity assumptions here.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

lemma rho_mul_apply (g h : G) (x : A.V) :
    A.ρ (g * h) x = A.ρ g (A.ρ h x) := by
  rw [map_mul]
  rfl

section
variable {A} [IsAlgClosed k]

theorem Irred.pair_self (h : A.Irred) : A.pair A = 1 :=
  IsIrreducible.finrank_intertwiningMap_self _

end


section Zero

theorem pair_self_pos_iff : 0 < A.pair A ↔ 0 < A.dim :=
  ⟨fun h => Nat.pos_of_ne_zero fun e => h.ne' (pair_of_dim_zero_left A A e),
    A.pair_self_pos⟩

end Zero

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Hom
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Artin equivariant Hom API

A few constructions not already directly supplied by
`Representation.IntertwiningMap`, and wrappers for convenience.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

section
variable {A B C}


variable (C) in
def preIso (e : A.Iso B) :
    B.Hom C ≃ₗ[k] A.Hom C :=
  LinearEquiv.ofLinearMap (pre C e.toIntertwiningMap) (pre C e.symm.toIntertwiningMap)
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => congrArg f (e.symm_apply_apply v))
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => congrArg f (e.apply_symm_apply v))

theorem pair_iso_left (C : Artin k G) (e : A.Iso B) : A.pair C = B.pair C :=
  (preIso C e).finrank_eq.symm

end

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Semisimple
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semisimplicity of Artin representations

Over compact groups in characteristic zero. We work with
subrepresentations, complements, and resulting splittings.
We also give some useful proof principles: finding a
constituent, peeling off a summand, and induction on
representations.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

variable [CompactSpace G] [CharZero k]


/-- If there are only scalar endomorphisms the representation is irreducible. -/
theorem irred_of_pair_self (h : A.pair A = 1) : A.Irred := by
  have hd : 0 < A.dim := A.pair_self_pos_iff.mp (by omega)
  refine A.irred_iff.mpr ⟨hd, fun W => ?_⟩
  by_cases hb : W.toSubmodule = ⊥
  · exact .inl hb
  obtain ⟨C,e,-⟩ := split_injection _ (A.incl_injective W)
  rw [← pair_iso_left _ e, ← pair_iso_right _ e, pair_prod_left, pair_prod_right,
    pair_prod_right] at h
  have := (A.subrep W).pair_self_pos
    (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb))
  have hc : C.dim = 0 := by
    by_contra! hn
    have := C.pair_self_pos (Nat.pos_of_ne_zero hn)
    omega
  have hd' := dim_iso _ _ e
  rw [dim_prod,hc,add_zero] at hd'
  exact .inr (Submodule.eq_top_of_finrank_eq hd')


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Character
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters classify Artin representations

Character equality iff isomorphism. Constituents and their
multiplicities. Linear independence. In `Irr` we retain
the character itself and arbitrarily choose its model `rep`.

For general characteristic-zero k, `mult` is an isotypic
multiplicity weighted by endomorphism-algebra dimension;
over algebraically closed k it is ordinary multiplicity.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)


variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

variable [IsAlgClosed k]


omit [IsTopologicalGroup G] [CompactSpace G] [CharZero k] in
@[simp] theorem Irr.mult_rep_self (i : Irr k G) : i.rep.mult i = 1 :=
  i.irred.pair_self

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Decompose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.acts_null _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_null
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decomposition by irreducible constituents

Over algebraically closed characteristic-zero coefficients.
An actual isomorphism is available by applying `isoOfCharacter` to
any of the character formulas and using `directSum`,
`sumOver`, `copies` and their character lemmas.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k] [IsAlgClosed k]

variable {M : Type*} [CommMonoid M] {f : Artin k G → M} {P : Artin k G → Prop}


section
omit [IsAlgClosed k]

@[to_additive (dont_translate := k G)]
theorem mulSupport_pow_mult (x : Irr k G → M) :
    Function.mulSupport (fun i => x i ^ A.mult i) ⊆ A.constituents := by
  intro i hi
  rw [Finset.mem_coe, mem_constituents]
  exact Nat.pos_of_ne_zero fun e => hi (by simp only [e,pow_zero])

/-- Extend values on irreducibles by multiplicity. -/
@[to_additive (dont_translate := k G) extendAdditive]
def extendMultiplicative (x : Irr k G → M) (A : Artin k G) : M :=
  ∏ᶠ i, x i ^ A.mult i

@[to_additive (dont_translate := k G) extendAdditive_eq]
theorem extendMultiplicative_eq (x : Irr k G → M) (s : Finset (Irr k G))
    (h : A.constituents ⊆ s) :
    extendMultiplicative x A = ∏ i ∈ s, x i ^ A.mult i :=
  finprod_eq_prod_of_mulSupport_subset _ ((mulSupport_pow_mult A x).trans h)

@[to_additive (dont_translate := k G) isAdditive_extend]
theorem isMultiplicative_extend (x : Irr k G → M) :
    IsMultiplicative (extendMultiplicative x) where
  base := by simp [extendMultiplicative]
  congr h := by unfold extendMultiplicative; rw [mult_congr h]
  prod A B := by
    classical
    rw [extendMultiplicative_eq (A.prod B) x (A.constituents ∪ B.constituents) (by simp),
      extendMultiplicative_eq A x _ (Finset.subset_union_left (s₂ := B.constituents)),
      extendMultiplicative_eq B x _ (Finset.subset_union_right (s₁ := A.constituents))]
    simp only [mult_prod, pow_add, Finset.prod_mul_distrib]

end


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_HomBaseChange
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Hom.coprod_apply _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.Irr.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.character_conj _root_.OAI.NumberTheory.Transcendence.Artin.character_descend _root_.OAI.NumberTheory.Transcendence.Artin.character_dual_dual _root_.OAI.NumberTheory.Transcendence.Artin.character_quotient _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.constituents_prod _root_.OAI.NumberTheory.Transcendence.Artin.descend_apply _root_.OAI.NumberTheory.Transcendence.Artin.descend_comp _root_.OAI.NumberTheory.Transcendence.Artin.dim_comp _root_.OAI.NumberTheory.Transcendence.Artin.dim_dual _root_.OAI.NumberTheory.Transcendence.Artin.dim_prod _root_.OAI.NumberTheory.Transcendence.Artin.dim_restrict _root_.OAI.NumberTheory.Transcendence.Artin.dim_subrep _root_.OAI.NumberTheory.Transcendence.Artin.dim_tensor _root_.OAI.NumberTheory.Transcendence.Artin.fst_apply _root_.OAI.NumberTheory.Transcendence.Artin.homComp_apply _root_.OAI.NumberTheory.Transcendence.Artin.homTriv_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.incl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inr_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_comp _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mem_constituents _root_.OAI.NumberTheory.Transcendence.Artin.mult_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.mult_prod _root_.OAI.NumberTheory.Transcendence.Artin.pair_dual _root_.OAI.NumberTheory.Transcendence.Artin.pair_null_left _root_.OAI.NumberTheory.Transcendence.Artin.pair_null_right _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_left _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_right _root_.OAI.NumberTheory.Transcendence.Artin.pair_quotient _root_.OAI.NumberTheory.Transcendence.Artin.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.quotient_apply _root_.OAI.NumberTheory.Transcendence.Artin.quotient_comp _root_.OAI.NumberTheory.Transcendence.Artin.snd_apply _root_.OAI.NumberTheory.Transcendence.Artin.triv_rho
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivariant Hom and extension of scalars

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)
variable [IsTopologicalGroup G]
  (L : Type) [Field L] [Algebra k L]

open scoped TensorProduct

def tensorHomLinear :
    L ⊗[k] (A.Hom B) →ₗ[L] L ⊗[k] A.V →ₗ[L] L ⊗[k] B.V :=
  LinearMap.liftBaseChange L (LinearMap.baseChangeHom k L A.V B.V ∘ₗ
    IntertwiningMap.toLinearMapl A.ρ B.ρ)

omit [IsTopologicalGroup G] in
@[simp] lemma tensorHomLinear_tmul (c : L) (f : A.Hom B) :
    A.tensorHomLinear B L (c ⊗ₜ f) = c • f.toLinearMap.baseChange L := by
  rw [tensorHomLinear, LinearMap.liftBaseChange_tmul]
  rfl

def tensorHom : L ⊗[k] (A.Hom B) →ₗ[L] (A.baseChange L).Hom (B.baseChange L) where
  toFun x := ⟨A.tensorHomLinear B L x, by
    intro g
    induction x with
    | zero => simp
    | add x y ih ih' =>
      rw [map_add, LinearMap.add_comp, ih, ih', LinearMap.comp_add]
    | tmul c f =>
      rw [tensorHomLinear_tmul, baseChange_ρ, baseChange_ρ,
        LinearMap.smul_comp, LinearMap.comp_smul,
        ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, f.isIntertwining']⟩
  map_add' x y := IntertwiningMap.ext ((A.tensorHomLinear B L).map_add x y)
  map_smul' c x := IntertwiningMap.ext ((A.tensorHomLinear B L).map_smul c x)

section
open TensorProduct
variable {ι : Type} [DecidableEq ι] (b : Module.Basis ι k L)

theorem tensorHom_coeff (x : L ⊗[k] A.Hom B) (i : ι) (v : A.V) :
    equivFinsuppOfBasisLeft b (A.tensorHom B L x (1 ⊗ₜ[k] v)) i =
      (equivFinsuppOfBasisLeft b x i) v := by
  change equivFinsuppOfBasisLeft b (A.tensorHomLinear B L x (1 ⊗ₜ v)) i = _
  induction x with
  | zero => simp
  | add x y ih ih' => simp [ih, ih']
  | tmul c f =>
    rw [tensorHomLinear_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      smul_tmul', smul_eq_mul, mul_one,
      equivFinsuppOfBasisLeft_apply_tmul_apply, equivFinsuppOfBasisLeft_apply_tmul_apply]
    rfl

theorem coeff_rho (g : G) (x : L ⊗[k] B.V) (i : ι) :
    equivFinsuppOfBasisLeft b ((B.baseChange L).ρ g x) i =
      B.ρ g (equivFinsuppOfBasisLeft b x i) := by
  induction x with
  | zero => simp
  | add x y ih ih' => simp [ih, ih']
  | tmul c v =>
    rw [baseChange_ρ, LinearMap.baseChange_tmul, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]

include b in
theorem lift_coeff (F : (A.baseChange L).Hom (B.baseChange L)) :
    ∃ y : ι →₀ (A.Hom B), ∀ i v, y i v = equivFinsuppOfBasisLeft b (F (1 ⊗ₜ v)) i := by
  let F' : L ⊗[k] A.V →ₗ[L] L ⊗[k] B.V := F.toLinearMap
  let u : A.V →ₗ[k] ι →₀ B.V :=
    (equivFinsuppOfBasisLeft b).toLinearMap ∘ₗ F'.restrictScalars k ∘ₗ
      TensorProduct.mk k L A.V 1
  let y (i : ι) : A.Hom B :=
    ⟨Finsupp.lapply i ∘ₗ u, fun g => LinearMap.ext fun v => by
      change equivFinsuppOfBasisLeft b (F (1 ⊗ₜ A.ρ g v)) i = _
      have : (1 : L) ⊗ₜ[k] A.ρ g v = (A.baseChange L).ρ g (1 ⊗ₜ v) := by
        rw [baseChange_ρ, LinearMap.baseChange_tmul]
      rw [this, F.isIntertwining, coeff_rho]
      rfl⟩
  refine ⟨Finsupp.ofSupportFinite y ?_, fun _ _ => rfl⟩
  let a := Module.finBasis k A.V
  refine Set.Finite.subset (Set.finite_iUnion (fun j => (u (a j)).support.finite_toSet)) ?_
  intro i hi
  by_contra h
  refine hi (IntertwiningMap.ext (a.ext fun j => ?_))
  exact Finsupp.notMem_support_iff.mp (fun h' => h (Set.mem_iUnion.mpr ⟨j,h'⟩))


theorem tensorHom_bijective : Function.Bijective (A.tensorHom B L) := by
  classical
  let b := Module.Free.chooseBasis k L
  constructor
  · intro x y h
    refine (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => DFunLike.ext _ _ fun v => ?_)
    rw [← tensorHom_coeff, ← tensorHom_coeff, h]
  intro F
  obtain ⟨y,hy⟩ := lift_coeff A B L b F
  obtain ⟨x,rfl⟩ := (equivFinsuppOfBasisLeft b).surjective y
  refine ⟨x, DFunLike.ext _ _ fun v => ?_⟩
  change L ⊗[k] A.V at v
  induction v with
  | zero => simp
  | add v w ih ih' => rw [map_add, map_add, ih, ih']
  | tmul c v =>
    rw [show c ⊗ₜ[k] v = c • ((1 : L) ⊗ₜ[k] v) by simp [smul_tmul'], map_smul, map_smul]
    congr 1
    refine (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
    rw [tensorHom_coeff, hy]

end

/-- Equivariant Hom commutes with extension of scalars. -/
def baseChangeHomEquiv :
    L ⊗[k] (A.Hom B) ≃ₗ[L] (A.baseChange L).Hom (B.baseChange L) :=
  LinearEquiv.ofBijective _ (A.tensorHom_bijective B L)

@[simp] lemma baseChangeHomEquiv_tmul (c : L) (f : A.Hom B) :
    (A.baseChangeHomEquiv B L (c ⊗ₜ f)).toLinearMap = c • f.toLinearMap.baseChange L :=
  tensorHomLinear_tmul ..

@[simp] lemma baseChangeHomEquiv_tmul_apply (c : L) (f : A.Hom B) (x : L ⊗[k] A.V) :
    A.baseChangeHomEquiv B L (c ⊗ₜ f) x = c • f.toLinearMap.baseChange L x :=
  DFunLike.congr_fun (A.baseChangeHomEquiv_tmul B L c f) x

@[simp] theorem pair_baseChange : (A.baseChange L).pair (B.baseChange L) = A.pair B :=
  (A.baseChangeHomEquiv B L).finrank_eq.symm.trans Module.finrank_baseChange

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Coind
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Hom.coprod_apply _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.Irr.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.character_dual_dual _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.constituents_prod _root_.OAI.NumberTheory.Transcendence.Artin.dim_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.dim_subrep _root_.OAI.NumberTheory.Transcendence.Artin.fst_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.incl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inr_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mem_constituents _root_.OAI.NumberTheory.Transcendence.Artin.mult_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.mult_prod _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.pair_dual _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_left _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_right _root_.OAI.NumberTheory.Transcendence.Artin.pair_quotient _root_.OAI.NumberTheory.Transcendence.Artin.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.snd_apply _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Induction of Artin representations; Frobenius reciprocity

We use the usual coinduction model. Besides the usual right adjunction,
in our open finite-index situation with injective group map
we also give the left adjunction, using the natural extension-by-zero
inside the function model. In particular our inductions include
from open subgroups.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]
  (A : Artin k G) (B : Artin k H)
  (f : G →* H) (ho : IsOpenMap f) (hc : Continuous f)
  (hi : Function.Injective f)

/-- Evaluation on the induced representation. -/
def eval (h : H) : (A.coind f ho).V →ₗ[k] A.V where
  toFun x := x.val h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_rho (h t : H) (x : (A.coind f ho).V) :
    A.eval f ho t ((A.coind f ho).ρ h x) = A.eval f ho (t*h) x := rfl

theorem eval_mul (g : G) (t : H) (x : (A.coind f ho).V) :
    A.eval f ho (f g * t) x = A.ρ g (A.eval f ho t x) := x.prop g t


theorem eval_ext {x y : (A.coind f ho).V}
    (e : ∀ h, A.eval f ho h x = A.eval f ho h y) : x = y :=
  Subtype.ext (funext e)

def coindCounit : ((A.coind f ho).comp f hc).Hom A :=
  ⟨A.eval f ho 1, fun g => LinearMap.ext fun x => by
    change A.eval f ho (1 * f g) x = _
    rw [one_mul, ← mul_one (f g), eval_mul]
    rfl⟩

section Right

def liftToCoind (p : (B.comp f hc).Hom A) :
    B.Hom (A.coind f ho) where
  toLinearMap := {
    toFun x := ⟨fun h => p (B.ρ h x), fun g h => by
      change p (B.ρ (f g * h) x) = _
      rw [B.rho_mul_apply]
      exact p.map_rho g _⟩
    map_add' x y := Subtype.ext (funext fun h => by
      change p (B.ρ h _) = p (B.ρ h x) + p (B.ρ h y)
      rw [map_add,map_add])
    map_smul' c x := Subtype.ext (funext fun h => by
      change p (B.ρ h _) = c • p (B.ρ h x)
      rw [map_smul,map_smul]) }
  isIntertwining' t := LinearMap.ext fun x => Subtype.ext (funext fun h => by
    change p (B.ρ h (B.ρ t x)) = p (B.ρ (h*t) x)
    rw [B.rho_mul_apply])


/-- Right adjunction, evaluation at the identity. -/
def homToCoind : B.Hom (A.coind f ho) ≃ₗ[k] (B.comp f hc).Hom A where
  toFun p := (A.coindCounit f ho hc).comp (B.homComp _ f hc p)
  invFun := A.liftToCoind B f ho hc
  left_inv p := DFunLike.ext _ _ fun x => A.eval_ext f ho fun h => by
    change A.eval f ho 1 (p (B.ρ h x)) = _
    rw [p.map_rho,eval_rho,one_mul]
  right_inv p := DFunLike.ext _ _ fun x => by
    change p (B.ρ 1 x) = p x
    rw [map_one]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem homToCoind_apply (p : B.Hom (A.coind f ho)) (x : B.V) :
    A.homToCoind B f ho hc p x = A.eval f ho 1 (p x) := rfl

@[simp] theorem eval_homToCoind_symm (p : (B.comp f hc).Hom A) (x : B.V) (h : H) :
    A.eval f ho h ((A.homToCoind B f ho hc).symm p x) = p (B.ρ h x) := rfl

end Right


section Generator

/-- Generator in the identity coset. -/
def generator (hi : Function.Injective f) : A.V →ₗ[k] (A.coind f ho).V where
  toFun v := ⟨fun h => Function.extend f A.ρ 0 h v, by
    intro g h
    change Function.extend f A.ρ 0 (f g * h) v =
      A.ρ g (Function.extend f A.ρ 0 h v)
    by_cases hh : h ∈ f.range
    · obtain ⟨y,rfl⟩ := hh
      rw [← map_mul, hi.extend_apply, hi.extend_apply, A.rho_mul_apply]
    · have nh : f g * h ∉ f.range :=
        mt (f.range.mul_mem_cancel_left ⟨g,rfl⟩).mp hh
      rw [Function.extend_apply' _ _ _ nh, Function.extend_apply' _ _ _ hh]
      simp⟩
  map_add' v w := Subtype.ext (funext fun h => (Function.extend f A.ρ 0 h).map_add v w)
  map_smul' c v := Subtype.ext (funext fun h => (Function.extend f A.ρ 0 h).map_smul c v)

theorem eval_generator (h : H) (v : A.V) :
    A.eval f ho h (A.generator f ho hi v) = Function.extend f A.ρ 0 h v := rfl

@[simp] theorem eval_generator_apply (g : G) (v : A.V) :
    A.eval f ho (f g) (A.generator f ho hi v) = A.ρ g v := by
  rw [eval_generator, hi.extend_apply]

@[simp] theorem eval_one_generator (v : A.V) :
    A.eval f ho 1 (A.generator f ho hi v) = v := by
  simpa using eval_generator_apply A f ho hi 1 v


theorem eval_generator_of_notMem {h : H} (hn : h ∉ f.range) (v : A.V) :
    A.eval f ho h (A.generator f ho hi v) = 0 := by
  rw [eval_generator, Function.extend_apply' _ _ _ hn]
  rfl

theorem generator_map (g : G) (v : A.V) :
    A.generator f ho hi (A.ρ g v) = (A.coind f ho).ρ (f g) (A.generator f ho hi v) := by
  refine A.eval_ext f ho fun h => ?_
  rw [eval_rho]
  by_cases hh : h ∈ f.range
  · obtain ⟨y,rfl⟩ := hh
    rw [← map_mul, eval_generator_apply, eval_generator_apply, A.rho_mul_apply]
  · have hn : h * f g ∉ f.range :=
      mt (f.range.mul_mem_cancel_right ⟨g,rfl⟩).mp hh
    rw [eval_generator_of_notMem _ _ _ _ hh, eval_generator_of_notMem _ _ _ _ hn]

def coindUnit (hi : Function.Injective f) :
    A.Hom ((A.coind f ho).comp f hc) :=
  ⟨A.generator f ho hi, fun g => LinearMap.ext (generator_map A f ho hi g)⟩

/-- Generator in coset `h`, represented by `h`. -/
def packet (hi : Function.Injective f) (h : H) :
    A.V →ₗ[k] (A.coind f ho).V :=
  (A.coind f ho).ρ h ∘ₗ A.generator f ho hi


theorem rho_packet (h t : H) (v : A.V) :
    (A.coind f ho).ρ h (A.packet f ho hi t v) = A.packet f ho hi (h*t) v :=
  ((A.coind f ho).rho_mul_apply ..).symm

theorem eval_packet (h t : H) (v : A.V) :
    A.eval f ho h (A.packet f ho hi t v) = A.eval f ho (h * t) (A.generator f ho hi v) := rfl

@[simp] theorem eval_inv_packet (t : H) (v : A.V) :
    A.eval f ho t⁻¹ (A.packet f ho hi t v) = v := by
  rw [eval_packet, inv_mul_cancel, eval_one_generator]

theorem eval_inv_packet_ne (s t : H)
    (hn : (s : H ⧸ f.range) ≠ (t : H ⧸ f.range)) (v : A.V) :
    A.eval f ho s⁻¹ (A.packet f ho hi t v) = 0 := by
  rw [eval_packet, eval_generator_of_notMem _ _ _ _ (mt QuotientGroup.eq.mpr hn)]


section Reps

variable {ι : Type} (r : ι → H)

theorem eval_ext_reps (hr : Function.Surjective (fun i => (r i : H ⧸ f.range)))
    {x y : (A.coind f ho).V}
    (h : ∀ i, A.eval f ho (r i)⁻¹ x = A.eval f ho (r i)⁻¹ y) : x = y := by
  refine A.eval_ext f ho fun t => ?_
  obtain ⟨i,hi⟩ := hr ↑(t⁻¹)
  obtain ⟨g,hg⟩ := QuotientGroup.eq.mp hi.symm
  rw [inv_inv] at hg
  rw [show t = f g * (r i)⁻¹ by rw [hg,mul_inv_cancel_right], eval_mul, eval_mul, h]

variable [Fintype ι]

theorem eval_sum_packet (hr : Function.Injective (fun i => (r i : H ⧸ f.range)))
    (v : ι → A.V) (i : ι) :
    A.eval f ho (r i)⁻¹ (∑ j, A.packet f ho hi (r j) (v j)) = v i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), eval_inv_packet]
  exact fun j _ h => eval_inv_packet_ne _ _ _ _ _ _ (hr.ne (Ne.symm h)) _

theorem sum_packet_of_reps (hr : Function.Bijective (fun i => (r i : H ⧸ f.range)))
    (x : (A.coind f ho).V) :
    ∑ i, A.packet f ho hi (r i) (A.eval f ho (r i)⁻¹ x) = x :=
  A.eval_ext_reps f ho r hr.surjective
    (eval_sum_packet A f ho hi r hr.injective (fun i => A.eval f ho (r i)⁻¹ x))

end Reps

theorem sum_packet [Fintype (H ⧸ f.range)] (x : (A.coind f ho).V) :
    ∑ t : H ⧸ f.range, A.packet f ho hi t.out (A.eval f ho t.out⁻¹ x) = x :=
  sum_packet_of_reps _ _ _ _ _ (bijective_out f) _

include ho hi in
theorem atReps_surjective : Function.Surjective (A.atReps f) := by
  -- ho needed to have cosets finite
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  intro v
  exact ⟨_, funext (eval_sum_packet A f ho hi _ (bijective_out f).injective v)⟩

def coindEquiv (hi : Function.Injective f) :
    (A.coind f ho).V ≃ₗ[k] ((H ⧸ f.range) → A.V) :=
  LinearEquiv.ofBijective (A.atReps f)
    ⟨A.atReps_injective f, A.atReps_surjective f ho hi⟩


@[simp] theorem coindEquiv_apply (x : (A.coind f ho).V) (t : H ⧸ f.range) :
    A.coindEquiv f ho hi x t = A.eval f ho t.out⁻¹ x := rfl

variable {V : Type} [AddCommGroup V] [Module k V]

theorem ext_packet {p q : (A.coind f ho).V →ₗ[k] V}
    (e : ∀ t v, p (A.packet f ho hi t v) = q (A.packet f ho hi t v)) : p = q := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  refine LinearMap.ext fun x => ?_
  rw [← sum_packet A f ho hi x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => e ..

/-- Push out of the induction, on the underlying vector spaces. -/
def fromCoind (d : H → A.V →ₗ[k] V) :
    (A.coind f ho).V →ₗ[k] V :=
  have := finite_quotient_range f ho
  letI := Fintype.ofFinite (H ⧸ f.range)
  ∑ t : H ⧸ f.range, d t.out ∘ₗ A.eval f ho t.out⁻¹


theorem fromCoind_packet (d : H → A.V →ₗ[k] V)
    (hd : ∀ t g v, d (t * f g) v = d t (A.ρ g v))
    (t : H) (v : A.V) :
    A.fromCoind f ho d (A.packet f ho hi t v) = d t v := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  let s : H ⧸ f.range := t
  have e : (s.out : H ⧸ f.range) = s := s.out_eq
  unfold fromCoind
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · obtain ⟨g,hg⟩ := (QuotientGroup.eq (b := t)).mp e
    rw [LinearMap.comp_apply, eval_packet, ← hg, eval_generator_apply, ← hd, hg,
      mul_inv_cancel_left]
  · intro a _ hn
    have ne : (a.out : H ⧸ f.range) ≠ (t : H ⧸ f.range) :=
      fun he => hn (a.out_eq.symm.trans he)
    rw [LinearMap.comp_apply, eval_inv_packet_ne _ _ _ _ _ _ ne, map_zero]

end Generator


section Left

def preGenerator (hi : Function.Injective f) :
    (A.coind f ho).Hom B →ₗ[k] A.Hom (B.comp f hc) where
  toFun p := (homComp _ _ f hc p).comp (A.coindUnit f ho hc hi)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext_generator {p q : (A.coind f ho).Hom B}
    (e : ∀ v, p (A.generator f ho hi v) = q (A.generator f ho hi v)) :
    p = q := by
  refine IntertwiningMap.ext (A.ext_packet f ho hi (fun t v => ?_))
  change p ((A.coind f ho).ρ t (A.generator f ho hi v)) = q ((A.coind f ho).ρ t _)
  rw [p.map_rho, q.map_rho, e]

theorem preGenerator_surjective :
    Function.Surjective (A.preGenerator B f ho hc hi) := by
  intro p
  let d (t : H) : A.V →ₗ[k] B.V := B.ρ t ∘ₗ p.toLinearMap
  let F := A.fromCoind f ho d
  have hF (t : H) (v : A.V) : F (A.packet f ho hi t v) = B.ρ t (p v) :=
    A.fromCoind_packet f ho hi d (fun t g v => by
      change B.ρ (t * f g) (p v) = B.ρ t (p (A.ρ g v))
      rw [rho_mul_apply, p.map_rho]
      rfl) t v

  have hm (h : H) : F ∘ₗ (A.coind f ho).ρ h = B.ρ h ∘ₗ F := by
    apply A.ext_packet f ho hi
    intros
    rw [LinearMap.comp_apply, rho_packet, LinearMap.comp_apply, hF, hF, rho_mul_apply]
  refine ⟨⟨F,hm⟩, DFunLike.ext _ _ fun v => ?_⟩
  change F (A.generator f ho hi v) = p v
  have e := hF 1 v
  rw [packet, LinearMap.comp_apply, map_one, map_one] at e
  exact e

/-- Left adjunction, precomposition with the natural generator. -/
def homFromCoind (hi : Function.Injective f) :
    (A.coind f ho).Hom B ≃ₗ[k] A.Hom (B.comp f hc) :=
  LinearEquiv.ofBijective (A.preGenerator B f ho hc hi)
    ⟨fun _ _ h => A.ext_generator B f ho hi (DFunLike.congr_fun h),
     A.preGenerator_surjective B f ho hc hi⟩

@[simp] theorem homFromCoind_apply (p : (A.coind f ho).Hom B) (v : A.V) :
    A.homFromCoind B f ho hc hi p v = p (A.generator f ho hi v) := rfl


@[simp] theorem homFromCoind_symm_generator (p : A.Hom (B.comp f hc)) (v : A.V) :
    (A.homFromCoind B f ho hc hi).symm p (A.generator f ho hi v) = p v :=
  DFunLike.congr_fun ((A.homFromCoind B f ho hc hi).apply_symm_apply p) v

@[simp] theorem homFromCoind_symm_packet (p : A.Hom (B.comp f hc)) (h : H) (v : A.V) :
    (A.homFromCoind B f ho hc hi).symm p (A.packet f ho hi h v) = B.ρ h (p v) := by
  rw [packet, LinearMap.comp_apply, Hom.map_rho, homFromCoind_symm_generator]

end Left

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Open
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Induction from open subgroups

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G}
  (ho : IsOpen (H : Set G)) (W : Artin k H)

/-- Induction from an open subgroup. -/
abbrev fromOpen {H : Subgroup G} (W : Artin k H)
    (ho : IsOpen (H : Set G)) : Artin k G :=
  W.coind H.subtype ho.isOpenMap_subtype_val

variable (k) in
/-- Permutation module of an open subgroup. -/
abbrev perm {H : Subgroup G} (ho : IsOpen (H : Set G)) : Artin k G :=
  (triv k H).fromOpen ho


variable (k) in
/-- Distinguished coset vector. -/
def permPoint (ho : IsOpen (H : Set G)) : (perm k ho).V :=
  (triv k H).generator H.subtype ho.isOpenMap_subtype_val H.subtype_injective (1 : k)

/-- Equivariant maps from a permutation representation give subgroup invariants. -/
def homPerm : (perm k ho).Hom A ≃ₗ[k] (A.restrict H).ρ.invariants :=
  ((triv k H).homFromCoind A H.subtype ho.isOpenMap_subtype_val
      continuous_subtype_val H.subtype_injective).trans
    (A.restrict H).homTriv

@[simp] theorem homPerm_apply (p : (perm k ho).Hom A) :
    (A.homPerm ho p).val = p (permPoint k ho) := rfl


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Scalars
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_null
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Artin representations and extension of scalars

Between algebraically closed characteristic-zero fields, bijection on
irreducibles. In fact we don't need algebraic closedness on the target.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] (L : Type) [Field L] [Algebra k L]

@[simp] theorem character_baseChange_eq :
    (A.baseChange L).character = (B.baseChange L).character ↔
      A.character = B.character := by
  simp only [funext_iff, character_baseChange, (algebraMap k L).injective.eq_iff]


@[simp] theorem ker_baseChange : (A.baseChange L).ρ.ker = A.ρ.ker := by
  ext g
  change LinearMap.baseChange L (A.ρ g) = 1 ↔ A.ρ g = 1
  rw [← LinearMap.baseChange_one]
  exact (LinearMap.baseChangeHom_injective k A.V L).eq_iff

variable [CompactSpace G] [CharZero L]

variable [IsAlgClosed k]

variable {A} in
theorem Irred.baseChange (ha : A.Irred) : (A.baseChange L).Irred :=
  irred_of_pair_self _ ((pair_baseChange ..).trans ha.pair_self)

/-- Scalar extension on irreducibles. -/
def Irr.baseChange (i : Irr k G) : Irr L G :=
  .ofRep _ (i.irred.baseChange L)

@[simp] theorem Irr.character_baseChange (i : Irr k G) (g : G) :
    (i.baseChange L).character g = algebraMap k L (i.character g) := by
  simp [Irr.baseChange, Artin.character_baseChange]


@[simp] theorem mult_baseChange (i : Irr k G) :
    (A.baseChange L).mult (i.baseChange L) = A.mult i :=
  (mult_ofRep _ _ (i.irred.baseChange L)).trans (pair_baseChange ..)


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Blocks
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_null
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Blocks and determinants of equivariant maps

`post A T` records postcomposition by T on equivariant maps from A.
Here we prove:
* Free block coordinates: for irreducible A these vary without constraints
  and collectively give a full set of coordinates for the equivariant T,
  over algebraically closed characteristic-zero coefficient field.
* For T fixed, `det (post A T)` is a multiplicative invariant of A.
* Such determinants on induced representations; determinant on
  subgroup invariants.

See also `Scalars` for compatibility of irreducibles, multiplicities etc.
and `HomBaseChange` for a more direct extension of Hom.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

open LinearMap (det)

section Fixed

variable {B C}

/-- Restrict an equivariant map to subgroup-fixed vectors. -/
def onFixed (H : Subgroup G) :
    B.Hom C →ₗ[k] (B.restrict H).ρ.invariants →ₗ[k] (C.restrict H).ρ.invariants where
  toFun T := T.toLinearMap.restrict (by
    intro v hv g
    change C.ρ g (T v) = T v
    rw [← T.map_rho]
    exact congrArg T (hv g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem onFixed_apply (H : Subgroup G) (T : B.Hom C)
    (v : (B.restrict H).ρ.invariants) :
    (onFixed H T v).val = T v.val := rfl


end Fixed


section Blocks

variable {ι : Type} (R : ι → Artin k G)

/-- Coordinates via action on multiplicity spaces. -/
def blocks :
    B.Hom C →ₗ[k] ∀ i, (R i).Hom B →ₗ[k] (R i).Hom C :=
  LinearMap.pi (fun i => post (R i))

@[simp] theorem blocks_apply (T : B.Hom C) (i : ι) :
    blocks B C R T i = post (R i) T := rfl

end Blocks


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerPush
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Push and pull of representations of finite groups

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [DiscreteTopology G'] [Finite G']
  {G'' : Type} [Group G''] [TopologicalSpace G''] [DiscreteTopology G''] [Finite G'']
  (A : Artin k G) (B : Artin k G') (f : G →* G')

abbrev pull (B : Artin k G') (f : G →* G') : Artin k G :=
  B.comp f continuous_of_discreteTopology

abbrev push (A : Artin k G) (f : G →* G') : Artin k G' :=
  A.coind f (fun _ _ => isOpen_discrete _)

abbrev pushSub {H : Subgroup G} (W : Artin k H) : Artin k G :=
  W.fromOpen (isOpen_discrete _)


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerRelation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local-prime relation for Brauer induction

Fix g and p. Write g = z*gₚ with z = g^(p^k) using an idempotent
power map. In the centralizer C of z, consider the permutation
character ψ on cosets of a Sylow p-subgroup P. Then ψ(gₚ) is
a natural number prime to p (fixed points modulo p).

The translate x ↦ ψ(z⁻¹*x) can be made as an integral-coefficient
combination of characters induced from nilpotent subgroups. Indeed,
induce via P·Z(C) and use the scalar action of z on its irreducibles.
Coefficients are algebraic integers (roots of unity times natural numbers).
Induce on to G; the value at g is just ψ(gₚ), since among conjugates
t⁻¹*g*t, the support needs (t⁻¹*g*t)^(p^k)=z, or t ∈ C.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k] [IsAlgClosed k]

def FromNil (A : Artin k G) : Prop :=
  ∃ (H : Subgroup G) (_ : Group.IsNilpotent H) (W : Artin k H),
    A.character = W.pushSub.character


end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Span
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral character span

A property has two-of-three if it's defined on characters, and
any two of A,B,A⊕B imply the third. Then the property propagates
from generators to integral character span. The `On`-style use
case ("on odd representations...") works simply by declaring the
property false for disallowed representations.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] {P Q : Artin k G → Prop}

structure TwoOfThree (P : Artin k G → Prop) : Prop where
  base : P (null k G)
  congr {A B : Artin k G} : A.character = B.character → (P A ↔ P B)
  iff_right {A B : Artin k G} : P A → (P (A.prod B) ↔ P B)

omit [IsTopologicalGroup G] in
def charSpan (P : Artin k G → Prop) : AddSubgroup (G → k) :=
  AddSubgroup.closure (character '' {A | P A})

variable {A B C}

@[to_additive (dont_translate := k G)]
lemma IsMultiplicative.twoOfThree {M : Type*} [CommMonoid M] {f : Artin k G → M}
    (hf : IsMultiplicative f) :
    TwoOfThree (fun A => f A = 1) where
  base := hf.base
  congr e := by rw [hf.congr e]
  iff_right h := by rw [hf.prod, h, one_mul]

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerNilpotent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral Brauer induction from nilpotent subgroups

By `Interpolate`, to show 1 is in the character span it suffices,
for each g and p, to give some linear combination with algebraic
integer coefficients whose value at g is a natural number prime to p.
This is exactly `relation`; the relevant multiplicative closure
comes from the projection formula.

As usual once 1 is in the span so is every character, again by
projection formula.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k]

abbrev nilSpan (k : Type) [Field k]
    (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] :
    AddSubgroup (G → k) :=
  charSpan FromNil

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerSupport
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support through a quotient

Consider an additive invariant of representations of a finite group.
`Supported` means it vanishes on irreps nontrivial on a given subgroup.
For support on ker(f), pushing along f detects vanishing at zero.
Moreover if the invariant vanishes on pushforwards along e,
it vanishes everywhere provided f∘e has range equal to f's.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommMonoid M]

def Supported (N : Subgroup G) (d : Artin k G → M) : Prop :=
  ∀ A : Artin k G, A.Irred → ¬ N ≤ A.ρ.ker → d A = 0

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerGlue
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gluing support from proper subgroups

Suppose for every proper subgroup H containing the center, our additive
invariant composed with induction from H is supported through q
(i.e. on irreps, vanishes except on those factoring through q).
Two criteria for deducing global support, assuming the group is
not nilpotent:
* kernel of q central;
* a connectivity property on proper subgroups.

Both use determination from proper subgroups containing the center
(by Brauer induction from nilpotent subgroups).

In the connectivity case, choose a proper subgroup hitting the quotient,
subtract off an invariant factoring through the quotient so as to have
complete vanishing on induction from that subgroup; propagate such
vanishing down along inclusions, up along inclusions preserving image
in the quotient, and by conjugation.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G Q : Type} [Group G] [Group Q]
  {M : Type*} [AddCommGroup M]


variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]

def VanishesFrom (d : Artin k G → M) (H : Subgroup G) : Prop :=
  ∀ W : Artin k H, d W.pushSub = 0

def LocalSupport (q : G →* Q) (d : Artin k G → M) : Prop :=
  ∀ H : Subgroup G, Subgroup.center G ≤ H → H ≠ ⊤ →
    Supported (q.comp H.subtype).ker (fun W : Artin k H => d W.pushSub)

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois action

The Krull-topological group `GQp p` acts continuously and isometrically on `Qpbar p`,
`ℂ_[p]` and their integer rings. We also define inertia, (geometric) Frobenius representatives,
the unramified part of `Qpbar p`, and the cyclotomic character.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped action instances; see also the header of
`Local.Basic`. For residue fields, combining the action by an element of a subgroup with
`ResidueField.residue_smul` may lead to an instance diamond that commutes definitionally,
but not at instances transparency; you may want to coerce to the ambient group first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

/-! ### Isometric actions, completions -/

/-! ### Galois action -/

variable {p}

/-! ### Actions on integers and residue -/

/-! ### Inertia and Frobenius -/

variable {g h : GQp p} {q r : ℕ}

/-! ### Completed intermediate fields -/

/-! ### G-stable intermediate fields -/

/-! ### Unramified extension -/

open IntermediateField

variable (p)

/-- Inertia-fixed field. -/
def unram : IntermediateField ℚ_[p] (Qpbar p) :=
  fixedField (inertia p)

/-! ### Cyclotomic character -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local-global Galois theory: definitions

We encode *pointed* p-adic places of a number field inside `ℂ` via embeddings of
the full `qbar` into `Qpbar p`. The associated Frobenius elements are **geometric**
(inverse acts by a positive power on residue); we do not choose a distinguished one.

See also headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Restriction to qbar -/

section
variable (ι : qbar →+* Qpbar p)

theorem resQ_pre (σ : GQ) (g : GQp p) :
    resQ (ι.comp σ.toRingHom) g = σ⁻¹ * resQ ι g * σ := by
  apply AlgEquiv.ext
  intro x
  apply (ι.comp σ.toRingHom).injective
  rw [resQ_apply]
  change g (ι (σ x)) = ι (σ (σ.symm (resQ ι g (σ x))))
  rw [σ.apply_symm_apply, resQ_apply]

/-! ### Global cyclotomic character -/

end

/-! ### Associated local fields and Galois groups -/

variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

section Normal
variable [(GK K).Normal]

instance instNormalGQpLocalGal : (localGal K ι).Normal := by unfold localGal; infer_instance

instance instNormalGQpLocalInertia : (localInertia K ι).Normal := by unfold localInertia; infer_instance

instance instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField : IsGalois ℚ_[p] (localField K ι) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_localField]; infer_instance)

end Normal

/-! ### Residue cardinality and degree -/

/-- Absolute residue degree at the place (for number fields). -/
def resDeg : ℕ :=
  Nat.log p (resCard K ι)

/-! ### Frobenius -/

theorem isGeoFrobK_iff {σ : GK K} :
    IsGeoFrobK K ι σ ↔
      ∃ g : localGal K ι, IsGeoFrob (g : GQp p) (resCard K ι) ∧ resK K ι g = σ := by
  constructor
  · rintro ⟨g, ⟨hm, hg⟩, he⟩
    exact ⟨⟨g, hm⟩, hg, Subtype.ext he⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, ⟨g.prop, hg⟩, rfl⟩

/-! ### Place relation -/

/-! ### Topological Chebotarev interface -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerClifford
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clifford theory of weights

A primitive irreducible representation restricts to scalars
on any abelian normal subgroup.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin
open Arith Subgroup Representation

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  (A : Artin qbar G)
  (N : Subgroup G) [N.Normal] (χ : CFT.Char N)

def Primitive : Prop :=
  ∀ H : Subgroup G, center G ≤ H → ∀ W : Artin qbar H,
    A.character = W.pushSub.character → H = ⊤

namespace Clifford

local instance action : MulAction G (CFT.Char N) where
  smul g ψ := ψ.comp (MulAut.conjNormal g⁻¹).toMonoidHom continuous_of_discreteTopology
  one_smul ψ := DFunLike.ext _ _ fun x =>
    congrArg ψ (by change (MulAut.conjNormal (1:G)⁻¹) x = x; rw [inv_one,map_one]; rfl)
  mul_smul g t ψ := DFunLike.ext _ _ fun x =>
    congrArg ψ (by
      change (MulAut.conjNormal (g*t)⁻¹) x = _
      rw [mul_inv_rev,map_mul]
      rfl)


end Clifford

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerRelative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommGroup M]

variable [DiscreteTopology G] [Finite G]

def Test (N : Subgroup G) (d : Artin qbar G → M) : Prop :=
  ∀ (H : Subgroup G), Subgroup.center G ≤ H → ∀ χ : CFT.Char H,
    (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) → d χ.toArtin.pushSub = 0

def Below (M : Type*) [AddCommGroup M] (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G],
    Nat.card G < n → ∀ N, commutator G ≤ N → ∀ d : Artin qbar G → M,
      IsAdditive d → Test N d → Supported N d

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Pointed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois data in the global group

Images of local decomposition and inertia groups for a pointed prime,
and a choice of point over each finite place. Also choice of an arithmetic
Frobenius, once shown to exist in another file.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)

variable {K} [NumberField K] (v : FinPlace K)

abbrev decompGroup : Subgroup (GK K) := decompAt K (pointAt v)

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Euler
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler polynomials of Artin representations

Reverse characteristic polynomial of arithmetic Frobenius acting on
invariants under inertia. And the local ranks used in P5.
See `Local.Pointed` for the choices; independence proved elsewhere.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith Local

namespace Artin

variable {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k]
  (A : Artin k (GK K)) (v : FinPlace K)

def localRank : ℕ :=
  Module.finrank k (A.invariants (decompGroup v))

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Complex
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence


open Arith Local Set NumberField
open scoped Classical

namespace Artin

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A : Artin qbar (GK K)) (S : Finset (FinPlace K))


variable (K)

/-- Field-by-field validation of the L-function definition. -/
structure ComplexAt : Prop where
  frob {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  poly (A : Artin qbar (GK K)) {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) (g : GK K) :
    IsGeoFrobK K ι g⁻¹ →
    ∃ hg, A.localPoly (finPlace K ι) = A.eulerWith (inertiaAt K ι) g hg
  rank (A : Artin qbar (GK K)) {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    A.localRank (finPlace K ι) = Module.finrank qbar (A.invariants (decompAt K ι))
  spec (A : Artin qbar (GK K)) (S) (L) : A.IsComplexL S L ↔ L = A.complexL S
  ne (A : Artin qbar (GK K)) (S) (s : ℂ) : 1 < s.re → A.complexL S s ≠ 0
  den_ne (A : Artin qbar (GK K)) (v) (s : ℂ) : s.re ≠ 0 → A.eulerDen v s ≠ 0

/-- Existence, uniqueness, normalization, independence of choices. -/
class ComplexTheory : Prop where
  atField (K : IntermediateField ℚ ℂ) [NumberField K] : ComplexAt K

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_GaloisAPI
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois induction and parity

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField

variable {K L F : IntermediateField ℚ ℂ}

abbrev inclusion_GK (h : K ≤ L) :=
  Subgroup.inclusion (GK_antitone h)

theorem continuous_inclusion_GK (h : K ≤ L) : Continuous (inclusion_GK h) :=
  continuous_subtype_val.subtype_mk _

namespace Artin

variable {k : Type} [Field k]

@[simp] theorem dim_res (A : Artin k (GK K)) (h : K ≤ L) : (A.res h).dim = A.dim := rfl

@[simp] theorem res_res (A : Artin k (GK K)) (h : K ≤ L) (h' : L ≤ F) :
    (A.res h).res h' = A.res (h.trans h') := rfl

@[simp] theorem res_refl (A : Artin k (GK K)) : A.res le_rfl = A := rfl

section Ind

variable [NumberField L] (A A' : Artin k (GK L)) (B : Artin k (GK K)) (h : K ≤ L)

abbrev homToInd : B.Hom (A.ind h) ≃ₗ[k] (B.res h).Hom A :=
  A.homToCoind B _ (isOpenMap_inclusion_GK h) (continuous_inclusion_GK h)

end Ind

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Adic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic of normed fields

For an ultrametric normed field, we show that the topology on its valuation ring is adic
(for the ideal generated by any element of norm strictly between 0 and 1). We develop
some Hensel, integrality, DVR and residue APIs.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped instances, e.g. finite-module and
residue algebraicity results; see `Local.Basic`. A reminder about a Mathlib diamond:
when specializing an extension of residue fields `res K → res L` to the self-case,
the quotient `algebraMap` won't be defeq to the identity. Avoid this specialization,
or use `mapRes`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

/-! ### Adic topology -/

variable (p : ℕ) [Fact p.Prime]

/-! ### Integrality -/

/-! ### Residue and rank -/

section Orthogonal

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))

include hx

theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this

theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this

variable [FiniteDimensional K L]

omit hx
variable (K L)

omit [FiniteDimensional K L] in
theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩

scoped instance instFiniteDimensionalRes : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))

end Orthogonal

section Residue

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

open IntermediateField

scoped instance (priority := 100) instIsAlgebraicRes [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))

open Polynomial

/-! ### Effect of a dense embedding -/

end Residue

/-! ### Discreteness and the unramified norm condition -/

/-! ### Root lifting -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Frob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inertia and Frobenius

We prove existence of geometric Frobenius and the fact that it
generates the decomposition group modulo inertia. The key input
is surjectivity onto the residue Galois group, via lifting roots
of unity and infinite Galois theory; we also compute the index
after passage to the residue Galois group.

See headers `Local.Basic`, `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology


/-! ### Residue action -/

variable (p : ℕ) [Fact p.Prime]

theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))

abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))

/-- Residue action as a homomorphism. -/
def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)

variable {p}

variable (F : IntermediateField ℚ_[p] (Qpbar p))

/-- The residue field of F, as an intermediate field. -/
def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange

/-- Equivalence between `res F` and its image. -/
def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _

/-! ### Frobenius existence -/

/-! ### Frobenius generation -/

/-! ### Changing Frobenius at a fixed place -/

/-! ### Base change -/

/-! ### Inertia index -/

/-! ### Good primes -/

open NumberField

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_PointedFrob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conjugacy and pointed Frobenius
Specify `arithFrobAt`; generation; conjugacy package allowing a change of
point above a given place.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith

open Local

variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}

namespace Local.IsGeoFrobK

variable {g : GK K} (h : IsGeoFrobK K ι g)
include h

lemma mem_decompAt : g ∈ decompAt K ι := by
  obtain ⟨t,-,rfl⟩ := (isGeoFrobK_iff ..).mp h
  exact ⟨_,rfl⟩

end Local.IsGeoFrobK

/-- Conjugation by σ from pointed data ι to κ. -/
def ConjFrob (ι : qbar →+* Qpbar p) (κ : qbar →+* Qpbar q) (σ : GK K) : Prop :=
  ∀ g, IsGeoFrobK K ι g ↔ IsGeoFrobK K κ (MulAut.conj σ g)

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Rank
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gross ranks

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

theorem rho_bijective (g : G) : Function.Bijective (A.ρ g) :=
  (Module.End.isUnit_iff _).mp ((Group.isUnit g).map A.ρ)

theorem map_invariants_conj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    (A.invariants H).map (A.ρ σ) = A.invariants J := by
  have hb := A.rho_bijective σ
  ext y
  obtain ⟨x,rfl⟩ := hb.surjective y
  simp only [Submodule.mem_map, hb.injective.eq_iff, exists_eq_right, mem_invariants]
  symm
  rw [(MulAut.conj σ).surjective.forall]
  exact forall_congr' fun g => by
    rw [← h, ← rho_mul_apply, MulAut.conj_apply, inv_mul_cancel_right,
      rho_mul_apply, hb.injective.eq_iff]

def invariantsConj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    A.invariants H ≃ₗ[k] A.invariants J :=
  (LinearEquiv.ofBijective _ (A.rho_bijective σ)).ofSubmodules _ _
    (A.map_invariants_conj σ h)

end

open Arith Local

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Kummer
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kummer tests

The characters of GK furnished by nth roots, assuming μ_n is already
in K. We give the elementary unramifiedness test (also stated for
individual roots, not assuming that containment). From reciprocity,
nth powers are detected by their images at finite places, since the
associated Kummer character otherwise matches the trivial Hecke character.

Then we prove an enlargement lemma: finite sets of primes S can be
chosen so the S-units mod n embed in the S-local multiplicative groups
mod n. Here S denotes rational primes and we use all places above.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

open Local Place Filter Topology


variable {K : IntermediateField ℚ ℂ} [NumberField K] {p n : ℕ}
  [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-! ## Local inertia -/

/-! ## Kummer symbol -/

variable [NeZero n]

variable {ζ : K} (hζ : IsPrimitiveRoot ζ n)

def homValue (hζ : IsPrimitiveRoot ζ n) (t : Kˣ) : GK K →* qbar where
  toFun := value n t
  map_one' := div_self (root_ne t)
  map_mul' g h := by
    have : (h.val (root n t))^n = inclQbar K t := by
      rw [← map_pow, root_pow, apply_inclQbar]
    rw [value_eq hζ g this]
    unfold value
    rw [← mul_div_assoc, div_mul_cancel₀ _ ((map_ne_zero h.val).mpr (root_ne t))]
    rfl

def symbol (hζ : IsPrimitiveRoot ζ n) : Kˣ →* GalChar K where
  toFun t :=
    { toMonoidHom := homValue hζ t
      isOpen_ker := by
        apply (homValue hζ t).ker.isOpen_of_mem_nhds (g := 1)
        have h := (continuous_subtype_val.tendsto (1 : GK K)).eventually
          (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (root n t)) _)
        exact mem_of_superset h (fun _ he => (div_eq_one_iff_eq (root_ne t)).mpr he) }
  map_one' := Char.ext fun g => by
    change value n 1 g = 1
    rw [value_eq hζ g (x := 1) (by simp), map_one, div_one]
  map_mul' a b := Char.ext fun g => by
    change value n (a*b) g = value n a g * value n b g
    rw [value_eq hζ g (x := root n a * root n b) (by simp [mul_pow, root_pow]),
      map_mul, mul_div_mul_comm]
    rfl

/-! ## S-unit detection -/

open Idele

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_GalLift
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifts of field embeddings and conjugation
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {K L M : IntermediateField ℚ ℂ}
  [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L] [Algebra.IsAlgebraic ℚ M]

/-- Extend a field embedding to an automorphism of our fixed algebraic closure. -/
def GalLift (g : GQ) (i : K →+* L) : Prop :=
  ∀ x, inclAlg L (i x) = g (inclAlg K x)

namespace GalLift

variable {g g' : GQ} {i : K →+* L}

lemma one (h : K ≤ L) : GalLift 1 (inc h) := fun _ => rfl

lemma incl_iff (h : K ≤ L) : GalLift g (inc h) ↔ g ∈ GK K := by
  rw [mem_GK_iff_alg]
  exact forall_congr' fun _ => eq_comm

lemma mul {j : L →+* M} (h' : GalLift g' j) (h : GalLift g i) :
    GalLift (g' * g) (j.comp i) := by
  intro x
  rw [RingHom.comp_apply, h', h]
  rfl

lemma iff_mem (h : GalLift g i) : GalLift g' i ↔ g⁻¹ * g' ∈ GK K := by
  rw [mem_GK_iff_alg]
  unfold GalLift
  simp_rw [show ∀ x, inclAlg L (i x) = _ from h]
  exact forall_congr' fun _ => eq_comm.trans (g.symm.injective.eq_iff.symm.trans (by simp))

lemma pull_mem (h : GalLift g i) (σ : GK L) :
    g⁻¹ * (σ : GQ) * g ∈ GK K := by
  rw [mul_assoc, ← h.iff_mem]
  exact ((incl_iff (le_refl L)).mpr σ.prop).mul h

/-- Pullback on the Galois group. -/
def pull (h : GalLift g i) : GK L →ₜ* GK K where
  toFun σ := ⟨_, h.pull_mem σ⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop

@[simp] lemma coe_pull (h : GalLift g i) (σ : GK L) :
    (h.pull σ : GQ) = g⁻¹ * σ * g := rfl

end GalLift
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_zero _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

instance instSystemPlace : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport

@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl

@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Coverage
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Summary: place and Galois conventions

Corroboration results to help check the finite place conventions in
particular in paper 1. Includes:
* GK/localGal are the actual absolute Galois groups
  of the subfield of ℂ / the completion formed via ι;
* every finite place (prime; normalization compatible with ℚₚ)
  arises; equality = SamePlace; similarly for places (normalized
  valuations) of the algebraic closure; extensions of embeddings,
  change of embeddings;
* decomposition, inertia, Frobenius (geometric; all lifts);
* residue cardinality, degree, unramifiedness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

/-- Claims for each embedding. -/
structure PlaceIdentification (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  place : (finPlace K ι).resPrime.val = p
  norm (x : K) : (finPlace K ι).abv x = ‖ι (inclQbar K x)‖
  equality (ι') : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι'
  orbit (ι') : SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι'
  completion : CompleteSpace (localField K ι) ∧ DenseRange (toLocal K ι) ∧
    ∀ x : K, (toLocal K ι x : Qpbar p) = ι (inclQbar K x)
  residue : resCard K ι = (finPlace K ι).asIdeal.absNorm ∧ resDeg K ι = (finPlace K ι).f
  degree : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).e * resDeg K ι
  degreeOne : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1
  unram : localField K ι ≤ Local.unram p ↔ (finPlace K ι).e = 1
  localGalois :
    IsAlgClosure (localField K ι) (Qpbar p) ∧
    ∃ e : localGal K ι ≃ₜ* Gal(Qpbar p/localField K ι), ∀ g x, e g x = (g : GQp p) x
  restriction : Topology.IsClosedEmbedding (resK K ι) ∧
    ∀ g x, ι ((resK K ι g : GQ) x) = (g : GQp p) (ι x)
  decomposition (σ : GK K) :
    σ ∈ decompAt K ι ↔ ∀ x, ‖ι ((σ : GQ) x)‖ = ‖ι x‖
  inertia (σ : GK K) :
    σ ∈ inertiaAt K ι ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x - x)‖ < 1
  frobenius (σ : GK K) :
    IsGeoFrobK K ι σ ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x ^ resCard K ι - x)‖ < 1
  exists_frobenius : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  frobenius_coset (σ : GK K) : IsGeoFrobK K ι σ →
    ∀ τ, IsGeoFrobK K ι τ ↔ σ⁻¹ * τ ∈ inertiaAt K ι

end OAI.NumberTheory.Transcendence.Arith.Local
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_FiniteLevelSpec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Galois extensions: places and Frobenius — statement

See also `Local/Coverage` treating absolute groups.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local NumberField
open scoped Pointwise

structure FiniteLevelAt {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  decomp :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) =
      MulAction.stabilizer Gal(L/K) (finPlace L ι).asIdeal
  inertia :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K)
  frobenius :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    ∀ g : Gal(L/K), (∃ σ, IsGeoFrobK K ι σ⁻¹ ∧ restrictRel h σ = g) ↔
      IsArithFrobAt (𝓞 K) g (finPlace L ι).asIdeal

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_GalLift
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local data under lifts
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.GalLift

open Arith Local


variable {K L : IntermediateField ℚ ℂ} {σ : GQ} {i : K →+* L} {p : ℕ} [Fact p.Prime]
  (ι : qbar →+* Qpbar p)

section Algebraic

variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]

lemma localGal_le (h : GalLift σ i) :
    localGal L ι ≤ localGal K (ι.comp σ.toRingHom) := by
  intro g hg
  rw [mem_localGal, resQ_pre]
  exact h.pull_mem ⟨_,hg⟩

end Algebraic

end OAI.NumberTheory.Transcendence.GalLift
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite cyclotomic characters

We package standard roots of unity `tateRoot n` and additive characters `tateChar n` in
the field `qbar`, and the finite cyclotomic character `modCyc n` of `GQ`.
At n=0 the definitions give the trivial roots and characters.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence

open Complex
open scoped Real

/-- The standard additive character modulo n in the field of algebraic numbers. -/
def tateChar (n : ℕ) : AddChar (ZMod n) qbar :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    { toFun := fun a => ⟨ZMod.stdAddChar a, by
        change IsIntegral ℚ _
        apply IsIntegral.of_pow (NeZero.pos n)
        rw [← AddChar.map_nsmul_eq_pow]
        simp [isIntegral_one]⟩
      map_zero_eq_one' := Subtype.ext ZMod.stdAddChar.map_zero_eq_one
      map_add_eq_mul' := fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b) }

/-- Our primitive root of unity. -/
def tateRoot (n : ℕ) : qbar := tateChar n 1

@[simp] theorem tateChar_one (n : ℕ) : tateChar n 1 = tateRoot n := rfl

theorem coe_tateChar {n : ℕ} [NeZero n] (a : ZMod n) :
    (tateChar n a : ℂ) = ZMod.stdAddChar a := by
  rw [tateChar, dite_eq_right (NeZero.ne n)]
  rfl

theorem coe_tateChar_intCast (n : ℕ) (a : ℤ) :
    (tateChar n (a : ZMod n) : ℂ) = exp (2 * π * I * a / n) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [coe_tateChar, ZMod.stdAddChar_coe]

theorem coe_tateRoot (n : ℕ) :
    (tateRoot n : ℂ) = exp (2 * π * I / n) := by
  simpa using coe_tateChar_intCast n 1

theorem isPrimitiveRoot_tateRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (tateRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (tateRoot n : ℂ) n
  rw [coe_tateRoot]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)

theorem injective_tateChar (n : ℕ) [NeZero n] : Function.Injective (tateChar n) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← coe_tateChar, ← coe_tateChar, h]

@[simp] theorem tateChar_ne_zero {n : ℕ} (a : ZMod n) : tateChar n a ≠ 0 := by
  intro h
  simpa [h] using (tateChar n).map_add_eq_mul a (-a)

@[simp] theorem tateRoot_ne_zero (n : ℕ) : tateRoot n ≠ 0 := tateChar_ne_zero _

@[simp] theorem tateChar_pow {n : ℕ} (a : ZMod n) : tateChar n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp

@[simp] theorem tateRoot_pow (n : ℕ) : tateRoot n ^ n = 1 := tateChar_pow _

/-- The cyclotomic character of the absolute Galois group, finite level. -/
def modCyc (n : ℕ) : GQ →* (ZMod n)ˣ :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    (modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity).comp
      (MulSemiringAction.toRingAut GQ qbar)

theorem modCyc_apply (n : ℕ) [NeZero n] (σ : GQ) :
    modCyc n σ =
      modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity
        σ.toRingEquiv := by
  rw [modCyc, dite_eq_right (NeZero.ne n)]
  rfl

theorem modCyc_spec (σ : GQ) {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    σ z = z ^ (modCyc n σ).val.val := by
  rw [modCyc_apply]
  exact modularCyclotomicCharacter.spec qbar
    (isPrimitiveRoot_tateRoot n).card_rootsOfUnity σ.toRingEquiv
    (rootsOfUnity.mkOfPowEq z hz).property

theorem gal_tateChar (σ : GQ) {n : ℕ} (a : ZMod n) :
    σ (tateChar n a) = tateChar n ((modCyc n σ).val * a) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [modCyc_spec _ (tateChar_pow _), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]

theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)

theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete splitting and cyclotomic characters

This file relates complete splitting to Galois groups and embeddings;
computes cyclotomic characters on Frobenius and inertia; and proves
surjectivity results, including for the p-adic character on local inertia.
See headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Complete splitting -/

/-! ### Global cyclotomic characters -/

@[fun_prop]
theorem continuous_modCyc (n : ℕ) : Continuous (modCyc n) :=
  (isLocallyConstant_modCyc n).continuous

/-! ### Inertia surjectivity at p -/

/-! ### Evaluation away from p -/

/-! ### Kernels -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence and uniqueness of the logarithm

The local logarithm extends by Baer's criterion; uniqueness in Cp
uses approximation by balanced powers.
-/

noncomputable section
namespace PadicComplex
open LogTheory

variable {K : Type*} [NormedField K]

section Extension
variable [IsUltrametricDist K]


/-- Existence in a complete extension. -/
theorem exists_log (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CharZero K] [CompleteSpace K] : ∃ f : K → K, IsLog p f := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let t := Units.mk0 (p : K) hpne
  let q := QuotientGroup.mk' (Subgroup.zpowers t)
  let g : Additive (small K) →+ K := AddMonoidHom.mk'
    (fun x => localLog (x.toMul.val : K))
    (fun x y => localLog_mul p x.toMul.property y.toMul.property)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom
    (M := Additive (small K)) (N := Additive (Kˣ ⧸ Subgroup.zpowers t))
    (MonoidHom.toAdditive (q.comp (small K).subtype))
    (by exact injective_small t (norm_p_lt_one p K)) g
  refine ⟨(fun x => if hx : x ≠ 0 then h (.ofMul (q (Units.mk0 x hx))) else 0), ?_⟩
  constructor
  · simp
  · intro x y hx hy
    rw [OAI.dite_eq_left hx, OAI.dite_eq_left hy, OAI.dite_eq_left (mul_ne_zero hx hy), Units.mk0_mul, map_mul,
      ← map_add]
    rfl
  · have : q t = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    rw [OAI.dite_eq_left hpne, this]
    exact h.map_zero
  · intro x hx
    have h' : ‖1+x-1‖ < 1 := by simpa
    rw [OAI.dite_eq_left (close_ne h')]
    have he := DFunLike.congr_fun hh (.ofMul ⟨Units.mk0 _ (close_ne h'), h'⟩)
    change h (.ofMul (q (Units.mk0 _ (close_ne h')))) = localLog (1+x) at he
    rw [he]
    exact hasSum_localLog p hx

end Extension

end PadicComplex

open PadicComplex PadicComplex.LogTheory
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Log
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithms at finite places

A common API for exponentials and logarithms over completions of number fields,
including lattice estimates and multiplicative powers indices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open PadicComplex PadicComplex.LogTheory
open Filter Topology

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]


/-! ## Logarithms -/

def FinPlace.log (v : FinPlace K) : v.place.Completion → v.place.Completion :=
  Classical.epsilon (IsLog v.resPrime.val)

namespace PPlace

variable (v : PPlace K p)

instance instAlgebraPadicIntCompletionPlace : Algebra ℤ_[p] v.place.Completion :=
  ((algebraMap ℚ_[p] _).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

instance instIsScalarTowerPadicIntPadicCompletionPlace : IsScalarTower ℤ_[p] ℚ_[p] v.place.Completion :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [Fact p.Prime] in
def log : v.place.Completion → v.place.Completion := FinPlace.log v.val

lemma isLog : IsLog p v.log := by
  change IsLog p (Classical.epsilon (IsLog v.val.resPrime.val)
    : v.place.Completion → v.place.Completion)
  rw [v.property]
  exact Classical.epsilon_spec (exists_log p)

end PPlace

namespace FinPlace
variable (w : FinPlace K)

lemma isLog : IsLog w.resPrime.val w.log :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isLog

def logAdd : Additive w.place.Completionˣ →+ w.place.Completion where
  toFun x := w.log x.toMul
  map_zero' := w.isLog.one
  map_add' x y := w.isLog.mul x.toMul.ne_zero y.toMul.ne_zero

@[simp] lemma logAdd_ofMul (x : w.place.Completionˣ) :
    w.logAdd (.ofMul x) = w.log x := rfl

end FinPlace

namespace PPlace
variable (v : PPlace K p)

omit [Fact p.Prime] in
def logAdd : Additive v.place.Completionˣ →+ v.place.Completion := FinPlace.logAdd v.val

omit [Fact p.Prime] in
@[simp] lemma logAdd_ofMul (x : v.place.Completionˣ) :
    v.logAdd (.ofMul x) = v.log x := rfl

def rationalPrime : v.place.Completionˣ := Units.mk0 p (Nat.cast_ne_zero.mpr
  (Fact.out : p.Prime).ne_zero)

/-! ## Exponential on the small ball -/

def exp (x : v.place.Completion) : v.place.Completionˣ :=
  if h : ‖x‖ < expRadius p then
    Units.mk0 (NormedSpace.exp x) (close_ne (by
      rw [norm_exp_sub_one h]
      exact h.trans (expRadius_lt_one p)))
  else 1

end PPlace


/-! ## Norm-trace formula -/

/-! ## Index of multiplication-by-n -/

/-! ## Lattices -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Prime_PrimeIdeal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prime ideal theorem

Here in the form counting primes of degree 1. We need the Dedekind
zeta function (`Thesis.LTheory`) with simple pole. Use the classical
3-4-1 trick for nonvanishing on the edge. See `Tauberian` for the last
step to the natural mean.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter
open scoped Topology Classical

universe u

variable (K : Type u) [Field K] [NumberField K]

@[expose] def ones (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => v.f = 1)

namespace Analytic

variable {K}

def normReal (v : FinPlace K) : ℝ := v.asIdeal.absNorm

def x (v : FinPlace K) (s : ℂ) := Complex.exp (-s * Real.log (normReal v))

/-! ### Higher powers -/

def fiberEquiv (K : Type u) [Field K] [NumberField K] :
    ((p : Nat.Primes) × ↥(pPlaces K p.val)) ≃ FinPlace K :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    mem_pPlaces.trans Subtype.ext_iff.symm).trans (Equiv.sigmaFiberEquiv FinPlace.resPrime)

/-! ### Residues -/

/-! ### Nonvanishing -/

end Analytic

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Local
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

/-! # Local Fourier data

The additive character ψ (positive sign at infinity), module and Haar measures,
Fourier with negative sign and self-dual normalization, and test functions.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

def Congruent (y : K) (x : ∀ v : FinPlace K, (Place.fin v).Completion) : Prop :=
  ∀ w, ‖algebraMap K _ y - x w‖ ≤ 1

variable {y z : K} {x x' : ∀ v : FinPlace K, (Place.fin v).Completion}

lemma Congruent.add (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y+z) (x+x') := fun w => by
  rw [Pi.add_apply, map_add, add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h w) (h' w))

lemma Congruent.neg (h : Congruent y x) : Congruent (-y) (-x) := fun w => by
  rw [Pi.neg_apply, map_neg, ← neg_sub', norm_neg]
  exact h w

lemma Congruent.sub (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y-z) (x-x') :=
  by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma Congruent.phase_eq (h : Congruent y x) (h' : Congruent z x) :
    phase (-(Algebra.trace ℚ K y:ℝ)) = phase (-(Algebra.trace ℚ K z:ℝ)) := by
  have d := h'.sub h
  rw [sub_self] at d
  have hd : IsIntegral ℤ (z-y) := (FinPlace.isIntegral_iff _).mpr fun v => by simpa [-map_sub] using d v
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hd)
  rw [← div_eq_one_iff_eq (phase_ne_zero _), ← AddChar.map_sub_eq_div, phase_eq_one]
  refine ⟨n, ?_⟩
  rw [neg_sub_neg, ← Rat.cast_sub, ← map_sub, ← hn]
  simp

lemma exists_congruent (x : ∀ v : FinPlace K, (Place.fin v).Completion)
    (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ y, Congruent y x :=
  FinPlace.strong_approx _ h (R := fun _ => 1) (fun _ => zero_lt_one) (by simp)

variable (v : FinPlace K)

theorem exists_representative (x : (Place.fin v).Completion) :
    ∃ y : K, Congruent y (Pi.single v x) :=
  exists_congruent _
    (by filter_upwards [eventually_cofinite_ne v] with w hw; simp [hw])

def psiFin (x : (Place.fin v).Completion) : ℂ :=
  phase (-(Algebra.trace ℚ K (exists_representative v x).choose : ℝ))

lemma psiFin_eq (x : (Place.fin v).Completion) (h : Congruent y (Pi.single v x)) :
    psiFin v x = phase (-(Algebra.trace ℚ K y : ℝ)) :=
  Congruent.phase_eq (exists_representative v x).choose_spec h

lemma psiFin_eq_one (x : (Place.fin v).Completion) (h : ‖x‖ ≤ 1) :
    psiFin v x = 1 := by
  rw [psiFin_eq v x (y := 0)]
  · simp
  intro w
  by_cases hw : w = v
  · subst w; simpa
  simp [hw]

lemma psiFin_add (x x' : (Place.fin v).Completion) :
    psiFin v (x+x') = psiFin v x * psiFin v x' := by
  obtain ⟨y, hy⟩ := exists_representative v x
  obtain ⟨z, hz⟩ := exists_representative v x'
  rw [psiFin_eq v x hy, psiFin_eq v x' hz, psiFin_eq (y := y+z)]
  · rw [map_add,Rat.cast_add,neg_add,phase.map_add_eq_mul]
  rw [Pi.single_add]; exact hy.add hz

end Thesis
open Thesis

namespace Place

variable (v : Place K)

def Infinity.localTrace (w : InfinitePlace K) : (inf w).Completion →+ ℝ where
  toFun x := (w.mult : ℝ) * (Infinity.embedding w x).re
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

@[fun_prop] lemma Infinity.continuous_localTrace (w : InfinitePlace K) :
    Continuous (localTrace w) :=
  continuous_const.mul (Complex.continuous_re.comp (isometry_embedding w).continuous)

/-- Standard local additive character (archimedean positive sign).
At finite places this is defined using global approximation. -/
def psi : AddChar v.Completion ℂ :=
  match v with
  | .inf w => phase.compAddMonoidHom (Infinity.localTrace w)
  | .fin w => ⟨psiFin w, psiFin_eq_one w 0 (by simp), psiFin_add w⟩

lemma psi_fin_eq_one (w : FinPlace K) (x : (fin w).Completion) (hx : ‖x‖ ≤ 1) :
    (fin w).psi x = 1 :=
  psiFin_eq_one w x hx

@[simp] lemma norm_psi (x) : ‖v.psi x‖ = 1 := by
  cases v <;> exact norm_phase _

@[simp] lemma psi_ne_zero (x) : v.psi x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

lemma locallyConstant_psi_fin (w : FinPlace K) : IsLocallyConstant (fin w).psi := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [← div_eq_one_iff_eq (psi_ne_zero _ _), ← AddChar.map_sub_eq_div]
  exact psi_fin_eq_one _ _ (le_of_lt (by rwa [← dist_eq_norm]))

@[fun_prop] lemma continuous_psi : Continuous v.psi := by
  cases v with
  | inf w => exact continuous_phase.comp (Infinity.continuous_localTrace w)
  | fin w => exact (locallyConstant_psi_fin w).continuous

instance instMeasurableSpaceCompletion : MeasurableSpace v.Completion := borel _
instance instBorelSpaceCompletion : BorelSpace v.Completion := ⟨rfl⟩

instance instBorelSpaceUnitsCompletion : BorelSpace v.Completionˣ := unitsBorelSpace _

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Global
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Thesis

@[simp] lemma unitOf_val {F : Type*} [GroupWithZero F] (x : Fˣ) :
    unitOf x.val = x := by
  rw [unitOf, dite_eq_left x.ne_zero]; exact Units.ext rfl

end Thesis
open Thesis

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Integration
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integration on restricted products

`Projective μ ν`: for all sufficiently large finite blocks, projecting the measure μ
restricted to the corresponding open subgroup gives product of the local measures ν.

* `Projective.integral` — Euler product formula for pure tensors (absolute convergence).
* `projective_of_haar` turns normalization on one box into normalization on
  all large blocks, for Haar measures.

-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.RProd

open scoped RestrictedProduct ENNReal

variable {ι : Type*} {X : ι → Type*}

variable [∀ i, MeasurableSpace (X i)]

section Haar

variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, Group (X i)] [∀ i, IsTopologicalGroup (X i)]
  {A : ∀ i, Subgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]

omit [∀ i, BorelSpace (X i)] in
@[to_additive]
lemma exists_normalized_haar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsHaarMeasure ∧ Normalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 1 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).one_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (1 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (1 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.haarMeasure k, Measure.IsHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.haarMeasure k k = r
    rw [Measure.haarMeasure_self, mul_one]

@[to_additive]
lemma slice_mul_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsMulLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 1, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dite_eq_right (show i ∉ S from hi)]
      exact (A i).one_mem⟩
  have he : (y * ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i * z i ∈ _ ↔ _
    rw [show y i = 1 from dite_eq_right hi, one_mul]
  have he' : (x * ·) ∘ block S = block S ∘ (y * ·) := by
    have : x = block S y := Eq.symm (funext fun i => dite_eq_left i.property)
    rw [this]; rfl
  have h := (measurePreserving_mul_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_mul x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]

variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]

@[to_additive]
lemma projective_of_haar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : Normalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_mul_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_haar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])

end Haar

end OAI.NumberTheory.Transcendence.Arith.RProd
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PeriodRelations_Frobenius_Chebotarev_CyclicPreimages
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Chebotarev via cyclic preimages

For finite G and g ∈ G, rational prime p, count pairs (v,x):
v of degree one over p and x ∈ G conjugating a Frobenius representative
into g. We bound this count (cofinitely) by a weight with natural
mean one. This already implies Chebotarev, since summing the bounds
over all g gives no room left over.

Use the fixed field L of the preimage of H = zpowers g:
lift each pair (v,x) to a place w of L over v with g as a
Frobenius; as at most |H| pairs map to a given w, we need only count
primes of L giving g in its cyclic extension. Here use characters
and `PIT`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev

open Arith Arith.Local Arith.CFT Arith.Prime.PIT Filter
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {G : Type} [Group G]

namespace Abelian

variable (q : GK K →* G) (sur : Function.Surjective q)
    (ho : IsOpen (q.ker : Set (GK K)))

def eval (χ : G →* (↥qbar)ˣ) : G →* ℂ :=
  (qbar.val.toMonoidHom.comp (Units.coeHom _)).comp χ

def gal (χ : G →* (↥qbar)ˣ) : GalChar K :=
  ⟨(Units.coeHom _).comp (χ.comp q), Subgroup.isOpen_mono
    (fun x hx => by
      change ((χ (q x)) : qbar) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one, Units.val_one]) ho⟩

end Abelian

/-! ## Squeezing -/

/-! ## Prime counting to density -/

open Topology

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PeriodRelations_Score_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

/-- Additive score: sum of per-site contributions (and a constant). -/
def IsScore (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))

/-! ### Rates -/

open Filter Topology

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_Cube_Grid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped Classical BigOperators

variable {ι : Type}

@[simp] lemma step_self (i : ι) (k : ℕ) : step i k i = k := ite_eq_left rfl

lemma step_le (i : ι) (k : ℕ) (j : ι) : step i k j ≤ k := by
  unfold step; split <;> simp

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

lemma grid_unit_step (hx : x ∈ grid ι n) (i : ι) : x + step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le i 1 j) _).trans (mem_grid.mp hx j)

/-! ### Parameters for the two meshes -/

variable (r b : Batch)

open Filter Topology

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

variable (ι)
variable {ι}

variable {r b}

/-- The grid stencil. -/
def place (x : Tile ι r b) (i : ι) : Hidden ι r b :=
  ⟨x.val + step i 1, grid_unit_step x.property i⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_Cube_Displacement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

structure Frame (v : ι → Vec) (r b : Batch) (t : ℝ) (X : Type) [MetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → X
  F : ι → X
  tol : r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b : ℝ) * dist (g x) (g (x + step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n:ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * dist (F i) (F j) ≤ dist (v i) (v j) + t

namespace Frame

variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable (D : Frame v r b t X) {x : ι → ℕ} (i j : ι)

def pot (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * dist (D.g x) (D.F i) ^ 2

/-- Scaled progress towards `F j` in step `i`. -/
def progress (i j : ι) (x : ι → ℕ) : ℝ :=
  N r b * (D.pot j x - D.pot j (x + step i 1))

variable [Space X]

/-- Replacement sites: points on reference chords. -/
def y (x : ι → ℕ) (i : ι) : X := chord (D.g x) (D.F i) (time r b)

/-- Loss from replacement (scaled displacement). -/
def loss (x : ι → ℕ) (i : ι) : ℝ :=
  N r b * dist (D.g (x + step i 1)) (D.y x i)

/-- Pairwise distances, scaled back up. -/
def pair (x : ι → ℕ) (i j : ι) : ℝ :=
  N r b * dist (D.y x i) (D.y x j)

def skew (i j : ι) (x : ι → ℕ) : ℝ :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

/-- Geometric error budget for the stencil at x. -/
def bill (x : ι → ℕ) : ℝ :=
  (∑ i, D.loss x i) + ∑ i, ∑ j, (D.pair x i j - dist (v i) (v j))^2

end Frame

/-! ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/

section Regularize

variable {X : Type} [MetricSpace X] [Space X]

/-- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι X) : Prop :=
  ∀ (i : ι) (x : ι → ℕ), (∀ j, (x + step i (h i)) j ≤ m + h j) →
    n * dist (g x) (g (x + step i (h i))) ≤ h i * p i

end Regularize

/-! ### Constructing frames given anchor data -/

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_Cube_Scaffold
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

variable (K ι)

variable {K ι r b}

/-! ### Smoothing controls prices -/

def stencil {ι X : Type} (g : Mesh ι X) (x : ι → ℕ) : ι → X :=
  fun i => g (x + step i 1)

open CAT

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorHeight_Signs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

/-- Span the constant-one tensor by `n` pure integral tensors,
each contracting on a given stack. -/
def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

/-- Rectangle 3×4 so diagonals are 5. -/
def put : S → Plane :=
  ![!₂[0,0], !₂[3,0], !₂[3,4], !₂[0,4]]

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_ThermalPrice_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {t : ℝ}

/-- Address a price coordinate. -/
structure Coord where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → ℂ

attribute [instance] Coord.fin Coord.ne

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/PascalTriangular

/-! # The energy filtration of the exterior Pascal matrix -/

namespace Fermion

open Finset Matrix

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

theorem Codec.finite_dom (c : Codec α) : Finite α :=
  Finite.of_injective c.val c.inj

/-! ### Monotonicity and composition -/

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLLogic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

/-! ### Parallel derivations -/

namespace Test
variable {P Q : σ → Prop}

theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)

theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _

theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)

end Test

/-! ### Change of indexing set -/

/-! ### Decisions -/

/-! ### Structured labels -/

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)

/-! ### Repacking -/

/-! ### Product -/

/-! ### Array -/

/-! ### Option -/

theorem Fast.option (h : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by
    rw [len_option]
    have := h.len_le
    omega
  test := by
    let v (u : c.option.idx → Bool) (i : c.idx) := u (.inr i)
    have hv : ∀ i, Bit w (coords c.option.idx) 0 (v · i) := fun _ => Bit.coord _
    have yes := h.check_input v hv
    have no := Test.all (fun i => (hv i).eq (.const (k:=0) false))
    have b := Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())
    refine ((b.test.ite yes no).congr ?_).mono ?_
    · intro u
      constructor
      · intro hu
        split at hu
        · obtain ⟨a,ha⟩ := hu
          refine ⟨some a, funext ?_⟩
          rintro (_|i)
          · exact (by symm; assumption : true = u (.inl ()))
          · exact congrFun ha i
        · rename_i h0
          refine ⟨none, funext ?_⟩
          rintro (_|i)
          · exact (Bool.eq_false_iff.mpr h0).symm
          · exact (hu i).symm
      · rintro ⟨(_|a),rfl⟩
        · rw [ite_eq_right (by intro h0; cases h0)]
          exact fun _ => rfl
        · rw [ite_eq_left (by rfl)]
          exact ⟨a,rfl⟩
    · have : Nat.card c.idx ≤ k := h.len_le
      omega

/-! ### Tagged sum -/

theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) :
    (c.sum d).Fast w (3*(k+l)+5) := by
  refine ((h.option.prod g.option).restrict (l:=1) ?_).mono (by omega)
  have hd := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test).congr ?_
  rintro ⟨(_|a),(_|b)⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
  · exact iff_of_true rfl ⟨.inr b,rfl⟩
  · exact iff_of_true rfl ⟨.inl a,rfl⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)

end Codec

/-! ### Array indexing on derived values -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLArithmetic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

namespace Low

variable {x y : σ → ℤ}

theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk

theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)

theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩

theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩

theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega

theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)

theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)

theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)

end Low

/-! ### Signed arithmetic -/

namespace Digits

variable {x y : σ → ℤ}

theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd

theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)

theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)

end Digits

/-! ### Naturals -/

namespace NDigits

variable {x y : σ → ℕ}

theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h

theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i

theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)

theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)

end NDigits

/-! ### Unsigned words -/

theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)

namespace Codec

theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)

/-! ### Signed words -/

theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]

theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)

/-! ### Packing and ordering -/

variable (c : Codec α)

abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective

end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLLift
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting predicates

Two facts for our local checking budgets:

* Image labels under efficiently encodable/decodable maps are efficiently
  testable. Can extend integer outputs by zero outside.
* Lift a test to pairwise projections with unique helper columns.
  With enough helper columns, validity **and** helper data are forced
  just from pairwise agreement with valid inputs. This is used to encode
  advice so that potential challenges are indexable by short strings.

As above, bit costs depend on arities, not the number of possible
functions at a given arity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {σ α β : Type} {w k : ℕ}

/-! ## Testing images -/

namespace Codec

variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}

/-! ### Wiring into a larger word -/

variable {I : Type}

/-- Zero-padded wiring. -/
def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)

def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)

end Codec

/-! ## Pairwise projections -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Disk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

/-- Ability to lift boundary flows as if in a disk, to use when replacing a patch. -/
def OpenLift (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ l : List Plane, l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Soup

variable {s : Scale} (S : Soup s)

def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod

structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat

abbrev Config (x : s.Input) := {m // S.Valid x m}

def term (m : Multiset S.Row) : ℝ :=
  (2 : ℝ) ^ (S.exponent m) * S.weights m

def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val

open Classical in
def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)

open Classical in
/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})

structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)

end Soup

/-- See file header. -/
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host

variable {s : Scale} (F : Host s)

def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)

def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, (2 : ℝ) ^ (-(i.val : ℤ)) * F.pinCounts x i

end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskCable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map

variable (s : Scale)


theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [ite_eq_left rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])

theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q


/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {K K' X : Type*} {V W : Type}

/-- All sockets contributed by a multiset of records. -/
def sockets (sock : X → Port → Socket K) (m : Multiset X) : Multiset (Socket K) :=
  m.bind fun x => Multiset.tab (sock x)

/-- Balance of the sockets of a multiset of records. -/
def Bal (sock : X → Port → Socket K) (m : Multiset X) : Prop :=
  InBal (sockets sock m)

theorem inBal_tab {I : Type*} [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ g : I → I, Function.Involutive g ∧
      ∀ i, p (g i) = (p i).swap := by
  rw [InBal, Multiset.map_tab]
  refine ⟨fun h => Multiset.tab_involutive Prod.swap_swap h.symm, ?_⟩
  rintro ⟨g,hg,h⟩
  exact Multiset.tab_eq_iff.mpr ⟨hg.toPerm, fun i => (h i).symm⟩

theorem sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_prod (onPorts sock f)]
  rfl

theorem bal_tab [Finite V] {sock : X → Port → Socket K} {f : V → X} :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match (onPorts sock f) := by
  rw [Bal, sockets_tab, inBal_tab]
  exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩, h⟩, fun ⟨G,h⟩ => ⟨_, G.involutive, h⟩⟩

variable {A : Type}

/-- Read-only overlap of local environments. -/
def Env.sock (e : Env A) (i : Port) : Socket (Dart A) := ((e.self,i), e.nbr i)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarKnit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A language of local rules generating disk maps

We call it a "knit." It will let us work with sums of many graphs
at once, with all data and consistency checks stored locally. We do
not form a quotient by graph isomorphism: everything starts with
multisets.

See `Spec` for its use.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- A knit on `b` terminals with an auxiliary index set `D`.
Graphs can be assembled from its records by pairing sockets. In
every nonempty such assembly having at most one root (terminal 0),
sockets are injective, and we get a valid panel. -/
structure Knit (b : ℕ) (D : Type) where
  /-- Record type. -/
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  /-- Socket alphabet. -/
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (hm : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
      Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  /-- Additive statistics. -/
  charge : R → D → ℤ
  /-- A temperature for the compression algorithm; to users of compression,
  this field is just some unknown function. -/
  heat : R → ℕ

attribute [instance] Knit.finite

namespace Knit

variable {b : ℕ} {D : Type} (L : Knit b D)

/-- Number of roots (terminal 0). -/
def roots (m : Multiset L.R) : ℕ :=
  (m.map L.terminal).count (some ⟨0, L.pos⟩)

/-- Multisets exposing the specified bits at terminals. -/
def Exposes (x : Fin b → Bool) (m : Multiset L.R) : Prop :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i

/-- Validity of a configuration at inputs x. -/
structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m

/-- Configurations with specified terminal bits. -/
@[ext] structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows

/-- Total statistics. -/
def cost (m : Multiset L.R) : D → ℤ :=
  (m.map L.charge).sum

variable {L} {x : Fin b → Bool} {m : Multiset L.R} {V : Type} [Finite V]

@[simp] theorem exposes_tab {f : V → L.R} :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]

theorem Valid.nonempty (h : L.Valid x m) {f : V → L.R}
    (hf : Multiset.tab f = m) : Nonempty V := by
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq hcount.symm)).1
  exact ⟨v⟩

/-- Any configuration builds precisely one panel (given a tabulation). -/
theorem Valid.sound (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f hm h.roots.le

theorem Valid.exists_match (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal

theorem Valid.sock_inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact (h.sound hf hm).1

theorem Valid.inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective f := by
  intro v w h'
  have : ((v,0) : Dart V) = (w,0) := h.sock_inj hf (by simp [onPorts, h'])
  exact congrArg Prod.fst this

theorem Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)

instance instFintypeCfg : Fintype (L.Cfg x) := by
  letI := Fintype.ofFinite L.R
  have : Finite (L.Cfg x) :=
    Finite.of_injective (fun c => (⟨c.rows, c.valid.nodup⟩ : Finset L.R))
      fun _ _ h => Cfg.ext (congrArg Finset.val h)
  exact Fintype.ofFinite _

end Knit

/-- Kit = knit with sign weights. -/
structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1

def Kit.weight {b : ℕ} {D : Type} (L : Kit b D) (m : Multiset L.R) : ℤ :=
  (m.map L.wt).prod

variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : ∀ i, Kit (b i) D) (C : CostGate D)

open Classical in
/-- Scalar assembled from compressed slabs after fixing all exposed bits. -/
def bundleValue (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (bundle i).Cfg (x i),
    let cost := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j cost then
      (2:ℝ) ^ C.exponent j cost * ((∏ i, (bundle i).weight (c i).rows : ℤ) : ℝ)
    else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchLocal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local rules and open partition functions

A rule per vertex and port matching by the map specify a summation.
Each vertex chooses one of finitely many states, which determines
its weight in the product, as well as its messages. Across each edge
the two message pairs must match, in opposite order.

An open map has certain designated stubs called legs. Its partition
function depends on the messages there. On stubs not designated, the
message must match itself.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- States encodable in `w` bits, payloads of at most `w` bits in each
direction, weights in {-1,0,1}. -/
structure LocalRule.Small (r : LocalRule) (w : ℕ) : Prop where
  card : Nat.card r.state ≤ 2^w
  fst (s : r.state) (p : Port) : (r.msg s p).1 < 2^w
  snd (s : r.state) (p : Port) : (r.msg s p).2 < 2^w
  wt (s : r.state) : |r.wt s| ≤ 1

variable {V I : Type}

def LocalRule.messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) : ℕ × ℕ :=
  (r d.1).msg (s d.1) d.2

namespace Map

variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)

structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip (d : Dart V) (hd : d ∉ Set.range leg) : m (G.flip d) = (m d).swap
  leg (i : I) : m (leg i) = x i

open Classical in
/-- Open partition function on a finite map with designated legs. -/
def partition : ℤ :=
  ∑ᶠ s : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v)
    else 0

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Patch rule

Every bounded-size patch with an arbitrary order on its designated legs
can be replaced by a short signed sum of disk patches of size linear
in the number of legs, with dyadic factors.

Ordinarily the replacement respects a narrow width cap; exceptionally,
at the edges of the exponent window, greater widths are permitted.
Unlike `CrossingRule`, `PatchRule` asks for exact equality. This is
convenient when composing many replacements.

This is a modular variant of the patch theorem in OpenAI,
*Exponential approximate stabilizer rank and Pauli tests for product
states*.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Patch

/-- Replacement summand with `s` legs. -/
structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  e : ℤ

namespace Piece

variable {s : ℕ}

/-- Integer-valued partition function, without the factor of `2^e`. -/
def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ :=
  t.G.partition t.rule t.leg

structure Bounds (t : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((H:ℤ)+M)*w
  wide (v : Fin t.n) : (t.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < t.e → t.e < H*w → ∀ v, (t.rule v).Small (1000*w)

end Piece

/-- All patches of size ≤ K and width w expand within given budgets. -/
def CanExpand (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w)
    {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V)
    (_ : Function.Injective leg)
    (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → ℕ × ℕ, (G.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x

end Patch

def PatchRule : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧
    ∀ L H : ℕ, 2*M < L → 2*M < H →
      ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w

/-- Assembly node supplying the patch rule from the crossing rule. -/
def CrossingImpliesPatch : Prop :=
  CrossingRule → PatchRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Disk slab: signed sum on a fixed graph. -/
structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool

attribute [instance] Slab.finite

namespace Slab

variable {b : ℕ} (s : Slab b)

structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w

open Classical in
/-- Signed path count at fixed bits. -/
def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0

end Slab

namespace Grammar

/-- Record and socket encodability. -/
structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height

/-- Result of compressing a library of slabs. -/
structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0

attribute [instance] Compression.finite

end Grammar

/-- For small slabs (size `B p`, width `B t`), compress into a kit whose records
use `B (t+100)` bits. In any contraction of a tuple, with
total terminals ≤ M = N * B z, the tuple of kits approximates the result
(up to even integers and tiny errors) using at most M * B 1 records in total
per term of the expansion, across all slabs. -/
def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SoupFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit-complexity requirements on a Soup and Phase B specification

These are *local* formats. For example the number of charge coordinates
can be extremely large: we only require that all the *nonzero* charges at
an individual row can be specified together, through a sparse array with
correct sum. We also specify recognizers for the row, key, and coordinate
alphabets. This means the same object can be used:

* by a hypercube Host, where rows are densely packed across processors and
  checking the constraints involves sorting by coordinate;
* to synthesize a planar tensor evaluating a bounded-volume subsum, where
  brute force checks (e.g., visiting a coordinate once for each appearance)
  are also allowed;
* internally, transferring constraints to a new Soup through the recut.

We include the elementary calculus so across these uses the sparsity
and bit costs have the same definitions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Soup

variable {s : Scale}

/-- pid and its associated input bit. -/
def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool

/-- Local description of a Soup. -/
structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)

def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)

def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))

def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))

end Soup

/--
At all sufficiently large scales, any Soup meeting the phase-A
volume, key-sparsity and local complexity requirements can be
simultaneously approximated (mod 2) at every input by one meeting
the phase-B requirements.
-/
def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)

/-! ## Emission calculus -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Host
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale
open Codec
variable (s : Scale)

abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

end Scale

namespace Host

variable {s : Scale}

/-- Uncurried. -/
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c

/-- Local tensors are simple deterministic bounded signed tables. -/
structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run

end Host

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Final
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modular tensor diagonal: final step

The contradiction needs no optimization of parameters: both phases work
pointwise at every sufficiently large scale and preserve dependence on the
entire input (compression itself may be nonconstructive). Thus after doing
both phases we can set the input by diagonalization.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)

def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA

def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarProject
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

namespace Knit

/-- Area potential, additively summed over records (temperature is its log). -/
def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ :=
  (m.map fun r => base ^ L.heat r).sum

/-- A projection. -/
structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap

namespace Proj

variable {U L : Knit b D} {V : Type} (p : U.Proj L)

theorem matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) :=
  fun d => p.compatible (h d)

variable {x : Fin b → Bool}

theorem bal_of {m : Multiset U.R} (h : Bal U.sock m) :
    Bal L.sock (m.map p.forget) := by
  obtain ⟨W, _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact ⟨_, p.matches_of hG⟩

@[simp] theorem cost_map (m : Multiset U.R) :
    L.cost (m.map p.forget) = U.cost m := by
  simp [cost, p.charge]

@[simp] theorem mass_map (base : ℕ) (m : Multiset U.R) :
    L.mass base (m.map p.forget) = U.mass base m := by
  simp [mass, p.heat]

@[simp] theorem roots_map (m : Multiset U.R) :
    L.roots (m.map p.forget) = U.roots m := by
  simp [roots, p.terminal]

@[simp] theorem exposes_map (m : Multiset U.R) :
    L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes, p.terminal, p.bit]

theorem valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) := by
  constructor
  · rintro ⟨h, hr, he⟩
    exact ⟨h, p.bal_of h, by simpa, by simpa⟩
  · rintro ⟨h, -, hr, he⟩
    exact ⟨h, by simpa using hr, by simpa using he⟩

def cfg (c : U.Cfg x) : L.Cfg x :=
  ⟨c.rows.map p.forget, (p.valid_iff.mp c.valid).2⟩

@[simp] theorem rows_cfg (c : U.Cfg x) : (p.cfg c).rows = c.rows.map p.forget := rfl

end Proj
end Knit

namespace Kit

/-- A value-preserving refinement of a kit. -/
structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt (r : U.R) : L.wt (forget r) = U.wt r
  bijective (x : Fin b → Bool) : Function.Bijective (toProj.cfg (x := x))

namespace Refines

@[simp] theorem weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by
  simp [weight, p.wt]

end Refines

end Kit

/-! ## Economical coding of sockets -/

/-! ## Numerical layers -/

def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1, t.1), (s.2, t.2))

theorem Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto

/-- A two-layer kit. Bottom layer is the structure; the remaining
freedom is the choice of local states on that structure. -/
structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1

namespace Deck

variable (L : Deck b D)

def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := L.K × ℕ
  sock w i := Socket.pair (L.sock w.1 i) ((L.rule w.1).msg w.2 i)
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g (v : V) := (f v).1
    have hm' : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := L.sound hne G g hm' (by simpa [g] using hr)
    refine ⟨?_, hp⟩
    intro d e h
    exact hi (congrArg (fun p => (p.1.1,p.2.1)) h)
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := (L.rule w.1).wt w.2
  cheap w := L.cheap _ _

def proj : L.full.toKnit.Proj L.toKnit where
  forget w := w.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1

variable {V : Type}

theorem match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) fun v => (f v).2) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' fun d => Socket.pair_swap

variable {x : Fin b → Bool}

/-- Aggregate weight at a structural configuration. -/
def weight (c : L.Cfg x) : ℤ :=
  ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.1.rows

end Deck

/-! ## Disintegration over projected configurations -/

open Classical

variable {I : Type} [Fintype I]

variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then 2 ^ (C.exponent j q) else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

/-- A socket contributed by just one kind of record at just one port
measures how many times that record occurs. -/
theorem sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {p : Port}
    (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count (sock x p) = m.count x := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := ⟨d.1.1,(hx _ _ d.2).1⟩
    invFun i := ⟨(i.1,p), by simp [onPorts, i.2]⟩
    left_inv d := Subtype.ext (Prod.ext rfl (hx _ _ d.2).2.symm)
    right_inv _ := rfl
  }

theorem Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K}
    {m : Multiset X} (h : Bal sock m) {x y : X} {p q : Port}
    (hx : ∀ z i, sock z i = sock x p → z = x ∧ i = p)
    (hy : ∀ z i, sock z i = sock y q → z = y ∧ i = q)
    (he : sock y q = (sock x p).swap) :
    m.count x = m.count y := by
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]

/-- Matching on an index set. -/
def Fits (φ : I → I) (s : I → Socket K) : Prop := ∀ i, s (φ i) = (s i).swap

namespace Window

variable {k : I → ℕ}
open Map (embedDart)

variable (w : ∀ i, Window b (k i))

/-- Vertices of a family of windows. -/
abbrev Vert := (i : I) × (w i).V

end Window

namespace Grammar.Zipper

open Window

variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

/-- All records of a given window type. A record *is* a type-vertex pair. -/
def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)

/-- Leader of a window. -/
def leader (t : T) : Vert w := ⟨t,Classical.ofNonempty⟩

open Classical in
/-- Regroup whole windows. -/
def pack (m : Multiset (Vert w)) : Multiset T :=
  (m.filter (fun r => leader w r.1 = r)).map Sigma.fst

section
open Classical

theorem count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons r m ih =>
    rw [pack, Multiset.filter_cons]
    split
    · rename_i h
      have he : leader w t = r ↔ t = r.1 :=
        ⟨fun e => congrArg Sigma.fst e, fun e => by rw [e, h]⟩
      simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.count_cons, he, ← ih]
      rfl
    · have he : leader w t ≠ r := by rintro rfl; contradiction
      rwa [zero_add, Multiset.count_cons_of_ne he]

theorem count_flat (m : Multiset T) (r : Vert w) :
    (m.bind (rows w)).count r = m.count r.1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
        Multiset.count_cons, Nat.add_right_inj, rows, Multiset.count_tab]
    obtain ⟨s,v⟩ := r
    split
    · rename_i h
      change s = t at h
      subst s
      simp
    · rename_i h
      have : t ≠ s := Ne.symm h
      simp [this]

@[simp] theorem pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  rw [Multiset.ext]
  intro t
  rw [count_pack, count_flat]
  rfl

end

/-! ### Presenting a family -/

end Grammar.Zipper

/-! ### Factorization of numerical values -/

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

/-- Boundary messages of width `l`, compatible with the wiring. -/
@[ext] structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l

open Classical

end Window

/-! ### Terminal and cost statistics on assemblies -/

/-! ### Counting soups and tuples of soups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarReplace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factorization of configurations through windows

A `CutDeck` is a deck (two-layer grammar) where local labels have already set up
a good partition into small parts. We want to perform surgery on whole parts,
modifying the numerical layer. Here we give the structural setup:

* A **descriptor** of one part is just a multiset of at most `cap` records.
  We require that these records can be laid out in a window: connected;
  `OpenLift` for the later surgery; boundary recognizable from socket keys;
  common part name realized at a leader vertex. Make fixed, arbitrary layout
  choices.
* Every structural configuration expands uniquely as a multiset of
  descriptors (and these are distinct).
* One can study such a configuration using an **exhibit**, where the parts
  are indexed and we have a wiring of their boundaries. The graph assembled
  from the chosen windows is a genuine realization of the configuration.
  In particular we get both quantitative bounds and a factorization of
  its numerical value.

The partitioning certificates are not external global choices. Any putative
assembly of part descriptions, as long as the outer sockets balance and the root
count is right, will already correspond to a genuine configuration, and will
already be its partition. No multiplicity or consistency correction is needed.

We then formalize the replacement step. A `Catalog` gives a finite list
of alternative windows per descriptor. We show how to build a new deck
representing all assemblies of the alternatives. Each new configuration
is uniquely an old configuration with one choice per part.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function Window

/-- Deck decorated with a good partition. -/
structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own (r : R) (p : Port) : peer (sock r p).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (hv : toKnit.Valid x (Multiset.tab f))
      {G : Map V} (hm : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap

namespace CutDeck

variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)

def outer (s : Socket L.K) : Prop := L.peer s.1 ≠ L.peer s.2

/-! ### Existence of decomposition -/

/-! ### Presenting an assembly -/

/-! ### Exhibits -/

/-! ## The catalog and its expansion in a new deck

A catalog lists alternative windows per descriptor, suitably decorated
(new local rules, new temperature, pay a charge once per window). All
alternatives are allowed independently.

The key result is `Catalog.equiv`: the configurations of our new deck
project onto a subset of old configurations; the fiber over *every*
old configuration, given an exhibit, is just the product of the alternative
lists. The weight of each new configuration factors over the same wiring.
-/

end CutDeck

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Loom

variable {s : Scale} (L : Loom s) {V : Type}

def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f

def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)

structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0

structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

/-! ## Charges -/

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseABus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kit on a hypercube as a loom

Take a single compiled slab (a kit) for the local tensors of a host.
Unpack configurations of this kit placed at each processor. The goal
is one single loom for this large assembly.

* Vertex records are kit records stamped with a header (processor, input
  bit at that processor, pin).
* Besides carrying kit charges/exponents (with affine corrections), they
  mark inputs. We input the pid and bit via the root (terminal 0).
* The map weaves each kit, also matching across cables at terminals.
  In particular **cable data never needs to be named all at once**
  anywhere in this loom description.
* A configuration should describe a full "deal": a joint call (pin and
  wiring) and a kit configuration at each processor, satisfying the
  global cost gate.

This file implements the loom and bookkeeping on deals; correctness of
weaving is established separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit s.arity D
  gate : CostGate D

namespace Bus

attribute [instance] finite

variable {s : Scale} (B : Bus s)

/-! ## Loom definition -/

abbrev Record := s.Header × B.kit.R

def root : Fin s.arity := ⟨0,B.kit.pos⟩

def marked (t : B.kit.R) : Bool :=
  decide (B.kit.terminal t = some B.root)

theorem marked_iff (t : B.kit.R) : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff

def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record) : α :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0

def offset (i : s.Pin) (d : B.D) :=
  B.gate.slope d * s.shift i - B.gate.limit d

def Preamble (r : B.Record) : Prop :=
  ∀ a, B.kit.terminal r.2 = some (s.early a) → B.kit.bit r.2 = s.headerBit r.1 a

def Slot (d : Dart B.kit.R) (i : Fin s.L) (j : Fin s.n) : Prop :=
  B.kit.terminal d.1 = some (s.cable i j) ∧ d.2 = 0

def Fits (d d' : Dart B.kit.R) : Prop :=
  B.kit.sock d'.1 d'.2 = (B.kit.sock d.1 d.2).swap

def Internal (d d' : Dart B.kit.R) : Prop :=
  (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'

def Bridge (d d' : Dart B.kit.R) (i : Fin s.L) : Prop :=
  (∃ j, B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d

abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)

def Linked (d d' : Dart B.Record) : Prop :=
  (B.Internal (B.forget d) (B.forget d') ∧ d'.1.1 = d.1.1) ∨
    ∃ i, B.Bridge (B.forget d) (B.forget d') i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2

abbrev loom : Loom s where
  R := B.Record
  test e := B.Preamble e.self ∧ ∀ u, B.Linked (e.self,u) (e.nbr u)
  mark r := B.marked r.2
  label r := (r.1.1, r.1.2.1)
  D := B.D
  charge r := B.kit.charge r.2 + B.bonus B.offset r
  exp r := B.bonus s.shift r + B.kit.charge r.2 B.gate.τ
  weight r := B.kit.wt r.2
  weight_bound _ := B.kit.cheap _

/-! ## Deals -/

abbrev Deal (x : s.Input) :=
  Σ c : s.Call, ∀ p, B.kit.Cfg (s.query x c p)

variable {x : s.Input}

def records (t : B.Deal x) : Multiset B.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (s.header x t.1 p))

def cost (t : B.Deal x) :=
  ∑ p, B.kit.cost (t.2 p).rows

def Accepted (t : B.Deal x) : Prop :=
  B.gate.Accept (s.shift t.1.1) (B.cost t)

def exponent (t : B.Deal x) :=
  B.gate.exponent (s.shift t.1.1) (B.cost t)

def Bounded : Prop :=
  ∀ x (t : B.Deal x), B.Accepted t →
    (∑ p, (t.2 p).rows.card) ≤ s.loomCap ∧
    -(s.D : ℤ) ≤ B.exponent t ∧ B.exponent t ≤ 0

/-! ## Correctness condition

If deals always weave uniquely and conversely can be extracted from any
configuration, we get both regularity and correctness of evaluation. -/

structure Correct : Prop where
  neat (x : s.Input) (t : B.Deal x) :
    ∃ (V : Type) (_ : Finite V) (f : V → B.Record) (G : Map V),
      Multiset.tab f = B.records t ∧ B.loom.Neat G f
  extract (x : s.Input) (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseALoomHost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

/-- The required Kit size bounds. -/
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

set_option exponentiation.threshold 6000

abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseAWeave
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.weight_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.cost_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.exposes_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.mass_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.roots_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.rows_cfg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness of weaving

From the local environment checks and the aggregate marking constraint
we recover a bundle of configurations, one per processor, consistent
with the input and with reverse matching across cables. Conversely,
every such bundle can be woven in this way; thanks to socket injectivity,
the weaving is unique and regular, with genus bound given by the cables.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale} {B : Bus s}

theorem linked {V : Type} {G : Map V} {f : V → B.Record}
    (h : B.loom.Woven G f) (d : Dart V) :
    B.Linked (onDart f d) (onDart f (G.flip d)) :=
  (h d.1).2 d.2

theorem Linked.slot {d d' : Dart B.Record}
    (h : B.Linked d d') {i j} (hd : B.Slot (B.forget d) i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot (B.forget d') i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2 := by
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  · exact (h.1.1 ⟨i,j,hd⟩).elim
  · have : (i,j) = (i',j') :=
      s.cableTerm_injective s.headerLen (Option.some.inj (hd.1.symm.trans h₁.1))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨hpid,h₂,hpin,hbit⟩

/-! ## Extraction -/

structure Snapshot (B : Bus s) (x : s.Input) where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B.Record
  woven : B.loom.Woven G f
  inputs : B.loom.Inputs x (Multiset.tab f)

namespace Snapshot

attribute [instance] finite

variable {x : s.Input} (S : Snapshot B x) (p : s.pid)

abbrev Local := {v : S.V // (S.f v).1.1 = p}
abbrev head (v : S.Local p) := (S.f v).1
abbrev tile (v : S.Local p) := (S.f v).2
def inner : Map (S.Local p) := S.G.induce _
abbrev terminal (v : S.Local p) := B.kit.terminal (S.tile p v)

theorem inner_flip (d : Dart (S.Local p)) :
    let d' := (S.inner p).flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits (onDart (S.tile p) d) (onDart (S.tile p) d') := by
  dsimp only
  let a : Dart S.V := (d.1, d.2)
  have h : B.Linked (S.f d.1, d.2) (S.f (S.G.flip a).1, (S.G.flip a).2) := linked S.woven a
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  · have hp : (S.f (S.G.flip a).1).1.1 = p := (congrArg Prod.fst hh).trans d.1.property
    rw [S.G.induce_flip_of_pos _ d hp]
    exact ⟨hh,hfit.2⟩
  · have hp : (S.f (S.G.flip a).1).1.1 ≠ p := by
      rw [show _ = s.neighbor ((S.f d.1).1.1) i from hpid, d.1.property]
      intro h
      simpa [Scale.neighbor] using congrFun h i
    rw [S.G.induce_flip_of_neg _ d hp]
    exact ⟨rfl,hbridge.2.2⟩

theorem inner_match :
    (S.inner p).Match (onPorts B.kit.sock (S.tile p)) :=
  fun d => (S.inner_flip p d).2

abbrev Rooted (v : S.Local p) := S.terminal p v = some B.root

theorem rooted :
    ∃ v : S.Local p, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      ∀ w, S.Rooted p w → w = v := by
  let R := {v : S.V // B.marked (S.f v).2}
  have he :
      Multiset.tab (fun v : R => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab (fun q => (q, x q)) := by
    have := S.inputs
    rw [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab] at this
    exact this
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu : e u = p := e.apply_symm_apply p
  have hu' := he u
  rw [hu] at hu'
  refine ⟨⟨u, congrArg Prod.fst hu'⟩, (B.marked_iff _).mp u.property, congrArg Prod.snd hu', ?_⟩
  intro w hw
  let v : R := ⟨w,(B.marked_iff _).mpr hw⟩
  have hv : e v = p := (congrArg Prod.fst (he v)).symm.trans w.property
  exact Subtype.ext (congrArg (fun w : R => w.val) (e.injective (hv.trans hu.symm)))

theorem roots : B.kit.roots (Multiset.tab (S.tile p)) = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩

theorem panel : (S.inner p).Panel (S.terminal p) := by
  obtain ⟨v,_⟩ := S.rooted p
  exact (B.kit.toKnit.sound ⟨v⟩ _ _ (S.inner_match p) (S.roots p).le).2

def pin := (S.head p ((S.panel p).root B.root)).2.2

theorem head_eq (v : S.Local p) : S.head p v = (p, x p, S.pin p) := by
  have hc (w : S.Local p) : S.head p v = S.head p w :=
    ((S.panel p).preconn v w).const _ (fun d => (S.inner_flip p d).1.symm)
  obtain ⟨w,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property (Prod.ext
    (show (S.head p v).2.1 = x p from hc w ▸ hb)
    (congrArg (fun h => h.2.2) (hc _)))

def line : s.Cables :=
  fun i j => B.kit.bit (S.tile p ((S.panel p).root (s.cable i j)))

theorem pair (i : Fin s.L) (j : Fin s.n) :
    S.line p i j = S.line (s.neighbor p i) i j.rev ∧ S.pin (s.neighbor p i) = S.pin p := by
  let v := (S.panel p).root (s.cable i j)
  let a : Dart S.V := (v, 0)
  obtain ⟨hq,hs,hpin,hbit⟩ :=
    (linked S.woven a).slot ⟨(S.panel p).terminal_root (s.cable i j), rfl⟩
  change (S.f (S.G.flip a).1).1.1 = s.neighbor (S.f v).1.1 i at hq
  rw [v.property] at hq
  let w : S.Local (s.neighbor p i) := ⟨_,hq⟩
  have hw : w = (S.panel _).root (s.cable i j.rev) := (S.panel _).eq_root hs.1
  constructor
  · unfold line
    rw [← hw]
    exact hbit
  · change (S.head _ w).2.2 = (S.head _ v).2.2 at hpin
    rw [S.head_eq, S.head_eq] at hpin
    exact hpin

def call : s.Call :=
  ⟨S.pin s.origin, S.line, fun p i j => (S.pair p i j).1⟩

theorem head_call (v : S.Local p) : S.head p v = s.header x S.call p := by
  have e := s.neighbor_const S.pin (fun p i => (S.pair p i ⟨0,s.n_pos⟩).2) p s.origin
  rw [S.head_eq, e]
  rfl

theorem valid : B.kit.Valid (s.query x S.call p) (Multiset.tab (S.tile p)) := by
  refine ⟨bal_tab.mpr ⟨_,S.inner_match p⟩, S.roots p, Knit.exposes_tab.mpr ?_⟩
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · rw [s.ask_early, Scale.invoke, ← S.head_call p v]
    exact (S.woven v).1 a hv
  · rw [s.ask_cable, (S.panel p).eq_root hv]
    rfl

def deal : B.Deal x := ⟨S.call, fun p => ⟨_, S.valid p⟩⟩

end Snapshot

/-! ## Building -/

variable {x : s.Input}

structure Run (t : B.Deal x) where
  V : s.pid → Type
  [finite (p : s.pid) : Finite (V p)]
  tile (p : s.pid) : V p → B.kit.R
  G (p : s.pid) : Map (V p)
  fits (p : s.pid) : (G p).Match (onPorts B.kit.sock (tile p))
  tab (p : s.pid) : Multiset.tab (tile p) = (t.2 p).rows

namespace Run

attribute [instance] finite

open Map

variable {t : B.Deal x} (r : Run t) (p : s.pid)

def f (v : Sigma r.V) : B.Record :=
  (s.header x t.1 v.1, r.tile v.1 v.2)

theorem panel : (r.G p).Panel (B.kit.terminal ∘ r.tile p) :=
  ((t.2 p).valid.sound (r.tab p) (r.fits p)).2

abbrev map : Map (Sigma r.V) := s.joinCables r.panel

abbrev plug (d : Dart (r.V p)) := onDart r.f (embedDart p d)

abbrev stub := s.cableStub r.panel p

end Run

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorGraded
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# DSL bookkeeping with coarse grades

Take a sequence of fuel budgets, growing by (at least) a fixed power per
grade. We can infer the cost grade of a DSL expression as we build it up,
and typically only have to insert explicit budget proofs at the leaves,
or when changing grades. Thread width bounds along (for codec lengths, and
bit widths of quantities).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

/-- Current inputs. -/
structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ

variable {σ α β I : Type}

structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)

structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.fuel n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x

structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P

structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.fuel n
  digits : Digits S.b.w S.inputs (S.b.fuel n) (fun s => (x s : ℤ))

variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}

variable {P Q : σ → Prop}

class Numeric : Prop where
  fin (b : Budget) (k : ℕ) (hk : k ≤ 2 ^ b.fuel 0) :
    Recognize b 1 (Codec.fin k)
  val {σ : Type} {S : Source σ} {n k : ℕ} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val)
  add {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s)
  scale {σ : Type} {S : Source σ} {n : ℕ} {x : σ → ℕ} (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s)
  lt {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s < y s)
  le {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s ≤ y s)
  eq {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s = y s)

end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end


