-- Prove2me | solution 1 for OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T21:12:14.093853+00:00
-- url     : https://prove2.me/submissions/056c2c57-1fc6-4d35-a525-8e656a92daa4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sym.Card
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimeField
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Init
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Std
import Definitions.hex_3b.hex_58.Def_OAIQ556S000
import Definitions.hex_54.hex_13.Def_OAIQ683EF002
import Theorems.hex_96.hex_fd.Thm_OAI_Computability_BorderVNP_ProvedStretch_profile_q683
import Theorems.hex_d8.hex_ef.Thm_OAI_LinearAlgebra_SpectralBooks_PortGraph_ShapeCatalogue_nonempty_of_noPlane_q683
import Theorems.hex_74.hex_48.Thm_OAI_LinearAlgebra_SpectralBooks_exists_jointly_convex_spectral_plane_q683
import Theorems.hex_0b.hex_92.Thm_OAI_LinearAlgebra_SpectralBooks_hasProfileShortening_of_tree_q683
import Theorems.hex_76.hex_eb.Thm_OAI_LinearAlgebra_SpectralBooks_rank_and_exponent_of_nonTreeWireMetric_q683

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
namespace OAI

section OAICompat434

theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
end OAICompat434

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

open Turing
open StackEncoding

namespace Expr

variable {ι : Type*}

theorem size_disjoin_le (es : List (Expr ι)) (C : Nat)
    (h : ∀ e ∈ es, e.size ≤ C) : (disjoin es).size ≤ es.length * (C + 1) + 1 := by
  induction es generalizing C with
  | nil => simp [disjoin, size]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih C (fun f hf => h f (by simp [hf]))
    simp only [disjoin, size, List.length_cons, Nat.succ_mul]
    omega

end Expr

end BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

theorem cost_le (es : List (Expr ι)) (D : Nat)
    (h : ∀ e ∈ es, e.size ≤ D) : cost es ≤ es.length * D := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [cost_cons, List.length_cons, Nat.succ_mul]
    omega

theorem cost_ofFn {n : Nat} (es : Fin n → Expr ι) :
    cost (List.ofFn es) = ∑ i, (es i).size := by
  simp [cost, List.map_ofFn, List.sum_ofFn]

theorem cost_ofFn_le {n : Nat} (es : Fin n → Expr ι) (D : Nat)
    (h : ∀ i, (es i).size ≤ D) : cost (List.ofFn es) ≤ n * D := by
  have hc := cost_le (List.ofFn es) D (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact h i)
  simpa only [List.length_ofFn] using hc

end Batch

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

theorem step_gate_count_sum (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length = f.fragment.gates.length + ∑ i, (es i).size := by
  rw [step_gate_count, Batch.cost_ofFn]

theorem step_gate_count_le (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) (D : Nat) (h : ∀ i, (es i).size ≤ D) :
    (f.step es).fragment.gates.length ≤ f.fragment.gates.length + newWidth * D := by
  rw [step_gate_count]
  exact Nat.add_le_add_left (Batch.cost_ofFn_le es D h) _

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

theorem cableWidth (w : Fin j → Fin A) {p : Fin A → ℕ} (h : histogram w = p)
    (width : Fin A → ℕ) :
    ∑ i, width (w i) = ∑ a, p a * width a := by
  subst p
  simpa [histogram, positions, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ w width).symm

theorem decode_eq_some_iff (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    decode s = some w ↔ s = fun i => encode (w i) := by
  constructor
  · intro hs
    unfold decode at hs
    split at hs
    next h =>
      have heq := Option.some.inj hs
      funext i
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [encode] using congrArg Fin.val (congrFun heq i)
    next => contradiction
  · rintro rfl
    simp [decode, encode]

theorem readSpokes_eq_some_iff [Fintype P] (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    readSpokes first s = some w ↔ s = broadcast w := by
  constructor
  · intro h
    unfold readSpokes at h
    split at h
    next hs => exact funext fun u => (hs u).trans ((decode_eq_some_iff _ _).mp h)
    next => contradiction
  · rintro rfl
    rw [readSpokes, ite_eq_left (show ∀ u, broadcast w u = broadcast w first from fun _ => rfl)]
    exact (decode_eq_some_iff _ _).mpr rfl

open scoped Classical in

theorem sum_readSpokes [Fintype P] {R : Type*} [AddCommMonoid R] (first : P)
    (weight : (Fin j → Fin A) → R) :
    (∑ s, (readSpokes first s).elim 0 weight) = ∑ w, weight w := by
  classical
  have heq (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
      (readSpokes first s).elim 0 weight =
        ∑ w : Fin j → Fin A, if s = broadcast w then weight w else 0 := by
    cases h : readSpokes first s with
    | none =>
      have hn (w : Fin j → Fin A) : s ≠ broadcast w := fun hs =>
        (by simpa [h] using (readSpokes_eq_some_iff first s w).2 hs)
      simp [hn]
    | some w =>
      have htest (u : Fin j → Fin A) : s = broadcast u ↔ w = u := by
        rw [← readSpokes_eq_some_iff first, h, Option.some.injEq]
      simp [htest]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

variable {X R : Type*} [CommSemiring R]

theorem bankContraction_eq {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) :
    bankContraction p x table w =
      if histogram w = p then ∏ i, ∑ z, table (w i) (x i) z else 0 := by
  classical
  unfold bankContraction
  split
  next h =>
    rw [← Fintype.prod_sum (fun (a : Fin A) (z : Fin (p a) → I a) =>
      ∏ i, table a (x (slots w a h i)) (z i))]
    calc
      _ = ∏ a, ∏ i, ∑ z, table a (x (slots w a h i)) z := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Fintype.prod_sum _).symm
      _ = ∏ a, ∏ i ∈ (positions w a), ∑ z, table (w i) (x i) z := by
        apply Finset.prod_congr rfl
        intro a _
        rw [← Finset.prod_coe_sort (positions w a) (fun i => ∑ z, table (w i) (x i) z)]
        apply Fintype.prod_equiv (slots w a h).toEquiv
        intro i
        have hw : w (slots w a h i) = a := (Finset.mem_filter.mp (slots w a h i).property).2
        exact congrArg (fun b => ∑ z, table b (x (slots w a h i)) z) hw.symm
      _ = _ := Finset.prod_fiberwise Finset.univ w _
  next => rfl

open scoped Classical in

theorem profileContraction [Fintype P] {I : Fin A → Type*} [∀ a, Fintype (I a)]
    (first : P) (p : Fin A → ℕ) (x : Fin j → X) (table : ∀ a, X → I a → R) :
    (∑ s, (readSpokes first s).elim 0 (bankContraction p x table)) =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, ∑ z, table (w i) (x i) z := by
  rw [sum_readSpokes]
  simp_rw [bankContraction_eq]
  rw [Finset.sum_filter]

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

theorem network_placedAt (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).PlacedAt place := fun _ => rfl

theorem network_cost (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).cost =
      (j * Nat.clog 2 A : ℝ) * (∑ u, ‖place u‖) + ∑ a, (p a : ℝ) * (N a).cost := by
  classical
  have hplace (a : Fin A) (u : P) : (N a).position ((N a).attach u) = place u := hp a u
  unfold Network.cost
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp [hplace, Nat.cast_mul, ← Finset.mul_sum, mul_assoc]

theorem network_cost_le (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ)
    (htotal : ∑ a, p a = j) (c : ℝ) (hc : ∀ a, (N a).cost ≤ c) :
    (network N place hball j p).cost ≤ j * (c + Fintype.card P * Nat.clog 2 A) := by
  rw [network_cost N place hball hp]
  have hnorm : ∑ u, ‖place u‖ ≤ (Fintype.card P : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => hball u)
  have hbank : ∑ a, (p a : ℝ) * (N a).cost ≤ (j : ℝ) * c := by
    calc
      _ ≤ ∑ a, (p a : ℝ) * c := by gcongr with a; exact hc a
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, htotal]
  have hsel := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (j : ℝ) * Nat.clog 2 A)
  linarith only [hsel, hbank]

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

private theorem localProduct (y : (network N place hball j p).Assignment) :
    (∏ site, (network N place hball j p).read (tables N place hball j p first T) y x site) =
      let u := assignmentEquiv N place hball j p y
      weight N p first T x u.1 u.2.1 u.2.2 := by
  classical
  let R := network N place hball j p
  let V := fun site : Unit ⊕ P ⊕ (Σ a, (N a).Site) => R.read (tables N place hball j p first T) y x site
  change ∏ site : Unit ⊕ P ⊕ (Σ a, (N a).Site), V site = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  dsimp only [weight]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : (N a).Site) (i : Fin (p a)) =>
    (N a).read (T a) ((assignmentEquiv N place hball j p y).2.2 a i)
      ((assignmentEquiv N place hball j p y).2.1 a i) v)]
  rfl

omit [Fintype P] in
private theorem routed_iff (w : Fin j → Fin A) (hw : histogram w = p)
    (f : ∀ a, Fin (p a) → Ports bits) :
    (∀ u, terminalTest p ((broadcast (P := P) w) u) (fun a i => f a i u) (x u)) ↔
      f = fun a i => externalBlock x (slots w a hw i) := by
  constructor
  · intro h
    funext a i u
    obtain ⟨w', hwp, hc, hf⟩ := h u
    have hd := (decode_eq_some_iff ((broadcast (P := P) w) u) w).2 rfl
    have e := Option.some.inj (hc.symm.trans hd)
    subst w'
    exact hf a i
  · rintro rfl u
    exact ⟨w, hw, (decode_eq_some_iff _ _).2 rfl, fun _ _ => rfl⟩

open scoped Classical in
private theorem sum_feeders (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∑ f : ∀ a, Fin (p a) → Ports bits, ∑ z : ∀ a, Fin (p a) → (N a).Assignment,
      weight N p first T x s f z) =
      (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
  classical
  cases hs : readSpokes first s with
  | none =>
    have hn : ¬ originTest first p s := by rintro ⟨w, h, _⟩; simp [hs] at h
    simp [weight, hn]
  | some w =>
    by_cases hw : histogram w = p
    · have ho : originTest first p s := ⟨w, hs, hw⟩
      have hb : s = broadcast w := (readSpokes_eq_some_iff first _ _).1 hs
      subst s
      simp only [weight, ho, ite_true, if_true, one_mul, Fintype.prod_ite_zero, Finset.prod_const_one,
        routed_iff p x w hw, Option.elim_some, bankContraction, hw, dite_true]
      simp [ite_mul, Finset.sum_ite_irrel]
    · have hn : ¬ originTest first p s := by
        rintro ⟨w', hd, hwp⟩
        exact hw ((Option.some.inj (hs.symm.trans hd)) ▸ hwp)
      simp [weight, hn, bankContraction, hw]

theorem network_value :
    (network N place hball j p).value (tables N place hball j p first T) x =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, (N (w i)).value (T (w i)) (externalBlock x i) := by
  classical
  unfold Network.value
  calc
    _ = ∑ y, weight N p first T x y.1 y.2.1 y.2.2 :=
      Fintype.sum_equiv (assignmentEquiv N place hball j p) _ _ (localProduct N place hball p first T x)
    _ = ∑ s, (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      exact sum_feeders N p first T x s
    _ = _ := profileContraction first p (externalBlock x) _

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S T σ : Type*} {n : ℕ}

private theorem Ref.subst_inl_comp (r : Ref R σ n) (f : R → S) (g : S → T) :
    (r.subst Sum.inl f).subst Sum.inl g = r.subst Sum.inl (g ∘ f) := by cases r <;> rfl

private theorem Program.subst_inl_comp (p : Program R σ n) (f : R → S) (g : S → T) :
    (p.subst Sum.inl f).subst Sum.inl g = p.subst Sum.inl (g ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, ih, Ref.subst_inl_comp]

theorem Circuit.mapConstants_comp (c : Circuit R σ n) (f : R → S) (g : S → T) :
    (c.mapConstants f).mapConstants g = c.mapConstants (g ∘ f) := by
  simp only [Circuit.mapConstants, Circuit.subst, Ref.subst_inl_comp, Program.subst_inl_comp]

private theorem Ref.subst_inl_self (r : Ref R σ n) (f : R → R)
    (hf : ∀ x ∈ r.scalarLabels, f x = x) : r.subst Sum.inl f = r := by
  cases r with
  | const x => simp [Ref.subst, hf x (by simp [Ref.scalarLabels])]
  | var | gate => rfl

private theorem Program.subst_inl_self (p : Program R σ n) (f : R → R)
    (hf : ∀ x ∈ p.scalarLabels, f x = x) : p.subst Sum.inl f = p := by
  induction p with
  | nil => rfl
  | snoc p op a b ih =>
    rw [Program.subst, ih (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      a.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      b.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx]))]

theorem Circuit.mapConstants_self (c : Circuit R σ n) (f : R → R)
    (hf : ∀ x ∈ c.scalarLabels, f x = x) : c.mapConstants f = c := by
  simp only [Circuit.mapConstants, Circuit.subst,
    c.program.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx])),
    c.output.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx]))]

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

theorem coeffVector_map {σ K E : Type*} [CommSemiring K] [CommSemiring E] (d : ℕ)
    (h : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map h p) = h ∘ coeffVector d p := by
  funext i
  exact coeff_map h _ _

theorem borderSize_le_iff {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

theorem borderSize_spec {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (borderSize d p) p := borderSize_le_iff.mp le_rfl

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

theorem profile_placedAt (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).PlacedAt antipodalPosition := Profile.network_placedAt e.net antipodalPosition terminal_ball j p

theorem profile_value (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).value (e.profileTables j p first) x =
      ∑ word : Fin j → Fin e.count with Profile.histogram word = p,
        ∏ i, (e.net (word i)).value (e.table (word i)) (Profile.externalBlock x i) :=
  Profile.network_value e.net antipodalPosition terminal_ball p first e.table x

theorem profile_uniform_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ j (p : Fin e.count → ℕ), (∑ a, p a) = j →
      (e.profile j p).cost ≤ (1-ν) * (2*D*m*j) := by
  have hd : 0 < 2*(D:ℝ)*m := by positivity
  let ν := 1 - (e.cap + 2*D*(Nat.clog 2 e.count : ℝ)) / (2*D*m)
  refine ⟨ν, sub_pos.mpr ((div_lt_one hd).mpr e.strict), ?_⟩
  intro j p hp
  have h := Profile.network_cost_le e.net antipodalPosition terminal_ball e.placed j p hp e.cap e.cost_le
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat] at h
  calc
    _ ≤ j * (e.cap + (D:ℝ) * 2 * Nat.clog 2 e.count) := h
    _ = _ := by dsimp [ν]; field_simp <;> ring

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

variable {K : Type*} [Field K] {D m : ℕ}

theorem PaidIdentity.profileShortening (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    Nonempty (ProfileShortening K D m) := by
  obtain ⟨ν, hν, hcost⟩ := e.profile_uniform_saving hD hm
  let first : Fin D × Bool := (⟨0,hD⟩,false)
  refine ⟨⟨e.count, e.net, e.table, e.placed, e.identity, ν, hν, ?_⟩⟩
  intro j _ p hp
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
  have hs : ∑ a, Profile.histogram w a = j := by
    simpa using (Profile.cableWidth w rfl (fun _ => 1)).symm
  exact ⟨e.profile j _, e.profileTables j _ first, e.profile_placedAt j _, hcost j _ hs,
    e.profile_value j _ first⟩

end Crossing

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem eval_coefficientFunctional (f : E →ₗ[K] K) (p : MvPolynomial ι E)
    (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

theorem map_mem_imageClosure {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional]
  apply hx
  intro y hy
  rw [eval_coefficientFunctional, hp _ (hST y hy), map_zero]

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

private theorem specialization {k e a σ : Type*} [Field k] [Field a] {d m : ℕ}
    (g : VPVNP.Circuit (MvPolynomial e k) σ m) (t : MvPolynomial (DegreeMonomial σ d) k)
    (f : MvPolynomial e k →+* a) :
    eval₂ (f.comp C) (coeffVector d (g.mapConstants f).polynomial) t =
      f (eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t) := by
  rw [hom_eval₂, VPVNP.Circuit.map_polynomial]
  congr 1

theorem circuitImage_equation_baseChange [Infinite K] {d s : ℕ}
    (t : MvPolynomial (DegreeMonomial σ d) K)
    (ht : ∀ x ∈ circuitImage K σ d s, eval x t = 0) :
    ∀ x ∈ circuitImage E σ d s, eval x (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← specialization g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext x; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [VPVNP.Circuit.mapConstants_comp]
    apply VPVNP.Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext a; simp [f]
  rw [eval_map, ← hf, ← hc, specialization]
  change f u = 0
  rw [hu, map_zero]

theorem geometricApprox_of_baseChange [Infinite K] {d s : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s (map (algebraMap K E) p)) : geometricApprox d s p := by
  intro t ht
  have he := h (map (algebraMap K E) t) (circuitImage_equation_baseChange t ht)
  rw [coeffVector_map, ← map_eval] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

theorem geometricApprox_map_iff [Infinite K] (d s : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d s (map (algebraMap K E) p) ↔ geometricApprox d s p := by
  refine ⟨geometricApprox_of_baseChange, fun h => ?_⟩
  unfold geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ h
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants (algebraMap K E), by rw [c.map_polynomial, coeffVector_map]⟩

theorem borderApprox_map_iff (d s : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d s (map (algebraMap K E) p) ↔ BorderApprox d s p := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hcomp : (algebraMap (AlgebraicClosure K) (AlgebraicClosure E)).comp
      (algebraMap K (AlgebraicClosure K)) =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap K E) := by
    ext x
    exact i.commutes x
  simpa only [BorderApprox, map_map, hcomp] using
    (geometricApprox_map_iff (E := AlgebraicClosure E) d s (map (algebraMap K (AlgebraicClosure K)) p))

theorem borderSize_map (d : ℕ) (p : MvPolynomial σ K) :
    borderSize d (map (algebraMap K E) p) = borderSize d p := by
  apply Nat.le_antisymm
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mpr (borderSize_spec _ _))
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mp (borderSize_spec _ _))

theorem borderSize_intCast_eq {K F σ : Type*} [Field K] [Field F] (q d : ℕ)
    [CharP K q] [CharP F q] (p : MvPolynomial σ ℤ) :
    borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using (borderSize_map (E := K) d (map (Int.castRingHom k) p)).trans
      (borderSize_map (E := F) d (map (Int.castRingHom k) p)).symm
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero K
    let := CharP.charP_to_charZero F
    exact through ℚ

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Interpreted

open VPVNP

variable {R σ A : Type*} [Ring A] {n m : ℕ} (s : R → A) (x : σ → A)

theorem append_binary (p : Program R σ n) (op : BinOp) {a b : A}
    (ha : HasWire s x p a) (hb : HasWire s x p b) :
    ∃ q : Program R σ (n+1), Preserves s x p q ∧ HasWire s x q (op.apply a b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨p.snoc op u v, ?_, .gate (Fin.last _), ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨r.reindex Fin.castSucc, ?_⟩
    cases r <;> simp [Ref.reindex, Ref.read, Program.run]
  · simp [Ref.read, Program.run]

end Interpreted

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

theorem hasWire_const (p : Program R σ n) (a : R) : HasWire p (C a) :=
  ⟨.const a, rfl⟩

theorem hasWire_var (p : Program R σ n) (x : σ) : HasWire p (X x) :=
  ⟨.var x, rfl⟩

theorem append_binary (p : Program R σ n) (op : BinOp) {a b : MvPolynomial σ R}
    (ha : HasWire p a) (hb : HasWire p b) :
    ∃ q : Program R σ (n+1), Preserves p q ∧ HasWire q (op.apply a b) :=
  Interpreted.append_binary C X p op ha hb

end Homogenize

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {F σ : Type*} [Field F]

theorem borderApprox_of_ground {d s : ℕ} {p : MvPolynomial σ F}
    (hp : geometricApprox d s p) : BorderApprox d s p := by
  unfold BorderApprox geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ hp
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants _, by rw [c.map_polynomial, coeffVector_map]⟩

theorem borderSize_le_groundBorderSize (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ groundBorderSize d p := by
  classical
  exact borderSize_le_iff.mpr (borderApprox_of_ground
    (Nat.find_spec (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)))

theorem borderSize_eq_groundBorderSize [Infinite F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p = groundBorderSize d p := by
  classical
  refine le_antisymm (borderSize_le_groundBorderSize ..) (Nat.find_min' _ ?_)
  exact geometricApprox_of_baseChange (E := AlgebraicClosure F) (borderSize_spec d p)

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeBranches _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeInstruction _root_.OAI.Computability.VPVNP.VerifierMachineDecode.instDecidableKeyMatches _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.UniversalMachine.card_branches _root_.OAI.Computability.VPVNP.UniversalMachine.card_instruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP.UniversalMachine

private theorem signedPaths_halt (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 1) : signedPaths p t c = haltOutput c := by
  cases t <;> simp [signedPaths, h]

private theorem signedPaths_reject (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 0) : signedPaths p t c = 0 := by
  cases t <;> simp [signedPaths, haltOutput, h]

private theorem signedPaths_succ (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p (t + 1) c =
      signedPaths p t (choiceStep p c false) + signedPaths p t (choiceStep p c true) := by
  have hbad := signedPaths_reject p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [signedPaths, choiceStep, ha, hbad, signedPaths_halt p t c ha]
  by_cases hr : c.state.val = 0
  · simp [signedPaths, choiceStep, hr, signedPaths_reject p t c hr]
  cases h : branches p c <;> simp [signedPaths, choiceStep, ha, hr, h, hbad]

theorem signedPaths_eq_sum (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p t c =
      ∑ w : Fin t → Bool, haltOutput ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [signedPaths]
  | succ t ih =>
    rw [signedPaths_succ, ih, ih,
      ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

theorem signedCount_eq_sum_witnesses {n : ℕ} (x : Fin n → Bool) :
    signedCount x = ∑ w, signedWitness x w := by
  cases h : decode (List.ofFn x) <;> simp [signedCount, signedWitness, h, signedPaths_eq_sum]

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem of_le (hg : PolynomiallyBounded g) (h : ∀ n, f n ≤ g n) : PolynomiallyBounded f :=
  hg.of_eventually_le 0 fun n _ => h n

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

theorem succ : PolynomiallyBounded (fun n => n + 1) := id.add (const 1)

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

theorem size_matchAt (n j : ℕ) (word : Word) :
    (matchAt n j word).size ≤ 3 * word.length + 1 := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.size]
  | cons b word ih =>
    specialize ih (j + 1)
    by_cases hj : j < n
    · cases b <;> simp [matchAt, hj, literal, Expr.size] <;> omega
    · simp [matchAt, hj, Expr.size]

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private theorem size_rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : (rowOption j keep b).size ≤ 3 * n + 3 := by
  unfold rowOption
  split
  · rename_i h
    simp only [Expr.size, Expr.size_rename]
    have := size_matchAt n (rowStart j (rowBits b).length).val (rowBits b)
    have := j.isLt
    omega
  · simp [Expr.size]

theorem rowStep_size_le (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (h : extra ≤ n) : (rowStep n extra j keep).size ≤ 200000 * (n + 1) ^ 3 := by
  unfold rowStep
  have hb : ∀ e ∈ Finset.univ.toList.map (rowOption j keep), e.size ≤ 3 * n + 3 := by
    intro e he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    exact size_rowOption j keep b
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, card_branches] at hs
  calc
    _ ≤ _ := hs
    _ ≤ (1 + ((n + 2) * 81) + ((n + 2) * 81)^2) * (3 * n + 3 + 1) + 1 := by gcongr
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

theorem decoderWire_card (n : ℕ) :
    Fintype.card (DecoderWire n) = 2 + 9 * n * 2 * (n + 2) * 81 := by
  let e : DecoderWire n ≃ Unit ⊕ Unit ⊕ (Fin (9 * n) × Bool × InstructionKey n) :=
    { toFun := fun | .valid => .inl () | .empty => .inr (.inl ())
                   | .slot i c k => .inr (.inr (i, c, k))
      invFun := fun | .inl _ => .valid | .inr (.inl _) => .empty
                    | .inr (.inr (i, c, k)) => .slot i c k
      left_inv := by intro q; cases q <;> rfl
      right_inv := by rintro (_ | (_ | ⟨i,c,k⟩)) <;> rfl }
  rw [Fintype.card_congr e]
  simp [InstructionKey]
  ring

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

theorem header_length (len extra : ℕ) : (header len extra).length = len + 1 + extra := by
  cases extra <;> simp [header, unary, Nat.add_assoc]
  omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Fragment.toCircuit_eval _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace CookCircuit

open BinPackingGames.Foundations.Complexity

variable {σ : Type*}

private theorem next_size_le (b : Builder σ) (i : ℕ) (g : CookLevin.Gate) :
    (next b i g).size ≤ b.size + 4 := by
  cases g <;> simp only [next, emit] <;> omega

private theorem compile_size_le (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ) :
    (compile start b gs).size ≤ b.size + 4 * gs.length := by
  induction gs generalizing start b with
  | nil => simp [compile]
  | cons g gs ih =>
    have h := ih (start + 1) (next b start g)
    have h' := next_size_le b start g
    simp only [compile, List.length_cons]
    omega

theorem toTranscript_size_le (C : CookLevin.Circuit) : transcriptSize C ≤ 4 * C.gates.length := by
  simpa [transcriptSize, initial] using
    compile_size_le C.gates C.inputs (initial (fun i : Fin C.inputs => Sum.inl i))

end CookCircuit

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.Computability.VPVNP.VerifierNetwork.Frame.subst_eval _root_.OAI.Computability.VPVNP.VerifierNetwork.Frame.subst_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

theorem step_size_le (f : Frame σ τ) (es : ρ → Expr τ) (D : ℕ)
    (h : ∀ i, (es i).size ≤ D) :
    (f.step es).size ≤ f.size + Fintype.card ρ * D := by
  apply f.core.step_gate_count_le
  intro i
  simpa using h ((Fintype.equivFin ρ).symm i)

theorem steps_size_le (f : Frame σ τ) (es : ℕ → τ → Expr τ) (T D : ℕ)
    (h : ∀ t < T, ∀ i, (es t i).size ≤ D) :
    (f.steps es T).size ≤ f.size + T * (Fintype.card τ * D) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [steps_succ, Nat.succ_mul]
    have hp := ih fun t ht => h t (by omega)
    have hs := step_size_le (f.steps es T) (es T) D (h T (by omega))
    omega

theorem circuitSize_le (f : Frame σ τ) (out : τ) : f.circuitSize out ≤ 4 * f.size :=
  CookCircuit.toTranscript_size_le _

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private theorem beginExpr_size_le (n : ℕ) (i : DecodeState n) :
    (beginExpr n i).size ≤ 8 * (n + 1) := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [beginExpr, Expr.size]
    omega
  · simp only [beginExpr]
    split
    · have h := size_matchAt n 0 (header len extra)
      rw [header_length] at h
      have := len.isLt
      have := extra.isLt
      omega
    · simp only [Expr.size]
      omega

private theorem nextExpr_size_le (n t : ℕ) (i : DecodeState n) :
    (nextExpr n t i).size ≤ 200000 * (n + 1) ^ 3 := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [nextExpr, Expr.size]
    exact Nat.succ_le_of_lt (by positivity)
  · simp only [nextExpr]
    split
    · rw [Expr.size_rename]
      exact rowStep_size_le n extra pos (keepRow q t) (Nat.le_of_lt_succ extra.isLt)
    · simp only [Expr.size]
      exact Nat.succ_le_of_lt (by positivity)

private theorem finishExpr_size_le {n : ℕ} (q : DecoderWire n) :
    (finishExpr q).size ≤ 2 * (n + 1) ^ 3 + 1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Offset, pow_succ, Nat.mul_assoc, Nat.mul_comm]
  · intro e he
    obtain ⟨⟨len, extra, pos⟩, _, rfl⟩ := List.mem_map.mp he
    simp only [endpointExpr]
    split <;> simp [Expr.size]

private theorem query_count_le (n : ℕ) :
    Fintype.card (DecoderWire n) ≤ 2000 * (n + 1) ^ 2 := by
  rw [decoderWire_card]
  nlinarith [Nat.zero_le (n ^ 2)]

private theorem parse_width_le (n : ℕ) :
    Fintype.card (DecodeState n) ≤ 2001 * (n + 1) ^ 5 := by
  simp only [DecodeState, Offset, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn : n ≤ (n + 1) ^ 5 := by
    calc n ≤ n + 1 := by omega
         _ ≤ (n + 1) ^ 5 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (n + 1) ^ 5 + 2000 * (n + 1) ^ 2 * ((n + 1) * ((n + 1) * (n + 1))) := by
      gcongr
      exact query_count_le n
    _ = _ := by ring

theorem decoder_size_le (n : ℕ) : (decoder n).size ≤ 6000000000 * (n + 1) ^ 9 := by
  let first := (Frame.initial id).step (beginExpr n)
  have hfirst := Frame.step_size_le (Frame.initial id) (beginExpr n) _ (beginExpr_size_le n)
  have hparse := Frame.steps_size_le first (nextExpr n) (9 * n) _
    (fun t _ => nextExpr_size_le n t)
  have hfinish := Frame.step_size_le (parse n (9 * n)) finishExpr _ finishExpr_size_le
  change (decoder n).size ≤ (first.steps (nextExpr n) (9 * n)).size + _ at hfinish
  rw [Frame.initial_size, Nat.zero_add] at hfirst
  change first.size ≤ _ at hfirst
  have hw := parse_width_le n
  have hq := query_count_le n
  calc
    _ ≤ Fintype.card (DecodeState n) * (8 * (n + 1)) +
        9 * n * (Fintype.card (DecodeState n) * (200000 * (n + 1) ^ 3)) +
        Fintype.card (DecoderWire n) * (2 * (n + 1) ^ 3 + 1) := by omega
    _ ≤ 2001 * (n + 1) ^ 5 * (8 * (n + 1)) +
        9 * (n + 1) * (2001 * (n + 1) ^ 5 * (200000 * (n + 1) ^ 3)) +
        2000 * (n + 1) ^ 2 * (2 * (n + 1) ^ 3 + 1) := by
      gcongr
      omega
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {n r : ℕ}

theorem initialRegisterExpr_size_le (input : Fin n → ι) (empty : ι) (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).size ≤ 2 := by
  rcases j with q | ⟨b,i,s⟩
  · simp only [initialRegisterExpr]
    split_ifs <;> simp [Expr.size]
  · cases b <;> simp only [initialRegisterExpr]
    · split_ifs <;> simp [Expr.size]
    · simp [Expr.size]

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {r : ℕ}

theorem cellNext_size_le (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (C : ℕ)
    (ho : ∀ j a, (old j a).size ≤ C) (hp : present.size ≤ C)
    (hw : ∀ a, (write a).size ≤ C) (hm : ∀ k, (move k).size ≤ C) :
    (cellNext old present write move i s).size ≤ 12 * (C + 1) := by
  have hpos := present.size_pos
  have hcell (d : Fin 3) : (movedCell old write d i s).size ≤ C := by
    unfold movedCell
    split
    · simp only [Expr.size]
      omega
    · split <;> first | exact hw s | exact ho _ s
  have hall := Expr.size_disjoin_le
    (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)) (2 * C + 1) (by
      intro e he
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size]
      have := hcell d
      have := hm d
      omega)
  simp only [List.length_ofFn] at hall
  simp only [cellNext, Expr.mux, Expr.size]
  have := ho i s
  omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

variable {ι : Type*} {n r : ℕ}
variable (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
variable (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)

theorem size_selectedExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)
    (C : ℕ) (hslot : ∀ i b k, (slots i b k).size ≤ C) (hreg : ∀ i, (reg i).size ≤ C)
    (hchoice : choice.size ≤ C) : (selectedExpr slots reg choice f).size ≤
      20000 * (n + 2) ^ 2 * (C + 1) := by
  unfold selectedExpr
  have hb : ∀ e ∈ Finset.univ.toList.map (selectTerm slots reg choice f), e.size ≤ 7 * C + 9 := by
    intro e he
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp he
    simp only [selectTerm, Expr.mux, Expr.size]
    have hq := hreg (.inl z.state)
    have h₁ := hreg (.inr (false, windowCenter r, z.2.1))
    have h₂ := hreg (.inr (true, windowCenter r, z.2.2.1))
    have ht := hslot z.row true z.2.2.2
    have hf := hslot z.row false z.2.2.2
    omega
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, SelectIndex,
    InstructionKey, Symbol, Fintype.card_prod, Fintype.card_fin] at hs
  exact hs.trans (by ring_nf; omega)

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

variable {ι : Type*} {n r : ℕ}

theorem registerStepExpr_size_le (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (C : ℕ)
    (hs : ∀ i b k, (slots i b k).size ≤ C) (hr : ∀ j, (reg j).size ≤ C)
    (hb : choice.size ≤ C) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).size ≤ 500000 * (n + 2) ^ 2 * (C + 1) := by
  let B := 20000 * (n + 2) ^ 2 * (C + 1)
  have sel (f : InstructionKey n → Bool) : (selectedExpr slots reg choice f).size ≤ B :=
    size_selectedExpr slots reg choice f C hs hr hb
  have hbase : C + 1 ≤ (n + 2) ^ 2 * (C + 1) := by
    have hn : 0 < (n + 2) ^ 2 := by positivity
    simpa using Nat.mul_le_mul_right (C + 1) hn
  have hlarge : C ≤ B := by
    dsimp [B]
    rw [Nat.mul_assoc]
    omega
  rcases j with q | ⟨t, i, s⟩
  · have h₁ := sel fun _ => true
    have h₂ := sel fun k => decide (k.1 = q)
    have h₃ := hr (.inl ⟨1, by omega⟩)
    simp only [registerStepExpr, Expr.mux, fallbackState, Expr.size]
    dsimp [B] at h₁ h₂
    rw [Nat.mul_assoc] at h₁ h₂ ⊢
    omega
  · have hc := cellNext_size_le (fun j a => reg (.inr (t, j, a))) _ _ _ i s B
        (fun j a => (hr _).trans hlarge) (sel fun _ => true)
        (fun a => sel fun k => decide (keyWrite t k = a))
        (fun d => sel fun k => decide (keyMove t k = d))
    apply hc.trans
    dsimp [B]
    rw [Nat.mul_assoc, Nat.mul_assoc 500000]
    omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineIteration

open UniversalMachine VerifierMachineDecode
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

theorem card_slice (n T r : ℕ) : Fintype.card (Slice n T r) =
    n + T + (2 + 9 * n * 2 * (n + 2) * 81 + (n + 2 + 2 * ((2 * r + 1) * 3))) := by
  simp [Slice, decoderWire_card, WindowRegister, WindowCell, UniversalMachine.Symbol]

variable {n T r : ℕ} {σ : Type*} [Fintype σ]

private theorem layer_size_le (t : ℕ) (a : Slice n T r) :
    (layer t a).size ≤ 1000000 * (n + 2) ^ 2 := by
  rcases a with i | d | j
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · have hc : (choiceAt (n := n) (T := T) (r := r) t).size ≤ 1 := by
      unfold choiceAt
      split <;> rfl
    have h := registerStepExpr_size_le slotWire regWire (choiceAt (T := T) t) 1
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) hc j
    calc
      (layer t (.inr (.inr j))).size ≤ _ := h
      _ = _ := by ring

theorem accept_size_le (f : Frame σ (Slice n T r)) :
    (accept f).size ≤ f.size + T * (Fintype.card (Slice n T r) * (1000000 * (n + 2) ^ 2)) + 3 := by
  have hs := Frame.steps_size_le f layer T (1000000 * (n + 2) ^ 2)
    (fun t _ a => layer_size_le t a)
  have ho := Frame.step_size_le (simulate f) outputExpr 3 (fun _ => le_rfl)
  simp only [Fintype.card_unit, Nat.one_mul] at ho
  exact ho.trans (Nat.add_le_add_right hs 3)

end VerifierMachineIteration

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace SignedVerifier

open VPVNP VPVNP.UniversalMachine VPVNP.VerifierMachineDecode
open VPVNP.VerifierMachineIteration VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame (step_gate_count_sum)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

private theorem start_size_le (n T : ℕ) :
    (start n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 := by
  have h := Frame.step_size_le (parse n T) (initExpr n T) 2 (by
    rintro (i | d | j)
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · dsimp only [initExpr]
      exact initialRegisterExpr_size_le _ _ j)
  simpa [start, parse] using h

private theorem size_mono {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (e : ρ → Expr τ) : f.size ≤ (f.step e).size := by
  unfold Frame.size Frame.step
  rw [step_gate_count_sum]
  exact Nat.le_add_right _ _

private theorem frame_size_le (negative : Bool) (n T : ℕ) :
    (signFrame negative n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 +
      T * (Fintype.card (Slice n T T) * (1000000 * (n + 2) ^ 2)) + 9 := by
  have ha := accept_size_le (start n T)
  have hm : (simulate (start n T)).size ≤ (accept (start n T)).size := size_mono ..
  have hr := Frame.step_size_le (simulate (start n T)) (readSign negative n T) 6 (fun _ => by
    cases negative <;> simp [readSign, Expr.size])
  simp only [Fintype.card_unit, Nat.one_mul] at hr
  have hi := start_size_le n T
  unfold signFrame
  omega

theorem size_polynomiallyBounded (negative : Bool) : PolynomiallyBounded (size negative) := by
  let t (n : ℕ) := n ^ 100
  have ht : PolynomiallyBounded t := PolynomiallyBounded.id.pow _
  have h₂ := PolynomiallyBounded.id.add (.const 2)
  have hcard : PolynomiallyBounded (fun n => Fintype.card (Slice n (t n) (t n))) := by
    simp only [card_slice]
    have table := (PolynomiallyBounded.const 2).add
      (((((PolynomiallyBounded.const 9).mul .id).mul (.const 2)).mul h₂).mul (.const 81))
    have cells := ((PolynomiallyBounded.const 2).mul ht).add (.const 1)
    have tapes := (PolynomiallyBounded.const 2).mul (cells.mul (.const 3))
    exact (PolynomiallyBounded.id.add ht).add (table.add (h₂.add tapes))
  have hdecode := (PolynomiallyBounded.const 6000000000).mul (PolynomiallyBounded.succ.pow 9)
  have hstep := (PolynomiallyBounded.const 1000000).mul (h₂.pow 2)
  have hf : PolynomiallyBounded (fun n => (signFrame negative n (t n)).size) :=
    ((((hdecode.of_le decoder_size_le).add (hcard.mul (.const 2))).add
      (ht.mul (hcard.mul hstep))).add (.const 9)).of_le (fun n => frame_size_le negative n (t n))
  exact ((PolynomiallyBounded.const 4).mul hf).of_le fun n => (signFrame negative n (t n)).circuitSize_le ()

end SignedVerifier

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open scoped Classical

variable {k : ℕ} {I : Type*} [Fintype I]

theorem literalCount_meetCNF_const (c : I → CNF k) (n : ℕ) (hc : ∀ i, literalCount (c i) = n) :
    literalCount (meetCNF c) = Fintype.card I * n := by
  have h (s : List I) : literalCount (s.flatMap c) = s.length * n := by
    induction s with
    | nil => simp [literalCount]
    | cons i s ih =>
      change literalCount (c i ++ s.flatMap c) = (s.length + 1) * n
      rw [Nat.add_mul, Nat.one_mul, ← ih, ← hc i]
      simp [literalCount, Nat.add_comm]
  simpa [meetCNF] using h (indices I)

theorem literalCount_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) :
    literalCount (matchClauses flag bit target) = 3 * Fintype.card I + 1 := by
  simp [literalCount, matchClauses, Function.comp_def, Nat.mul_comm]
  omega

end HardnessCNF

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace TranscriptCNF

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF

variable {k g : ℕ} {σ : Type*}

theorem literalCount_append (a b : CNF k) : literalCount (a ++ b) = literalCount a + literalCount b := by
  simp [literalCount]

theorem literalCount_programClauses_le (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) :
    literalCount (programClauses constant input p wire) ≤ 7 * g := by
  induction p with
  | nil => simp [programClauses, literalCount]
  | @snoc j p h ih =>
    rw [programClauses, literalCount_append, Nat.mul_succ]
    apply Nat.add_le_add (ih _)
    cases h <;> simp [gateClauses, literalCount_matchClauses]

end TranscriptCNF

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace SignedCNF

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF MvPolynomial
open TranscriptCNF
open scoped Classical

variable {n : ℕ}

private theorem prod_fill (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) (hs : signedWitness x w ≠ 0) :
    (∏ i, if fill x w i then (weight n i).elim X C else 1) =
      C (signedWitness x w) * ∏ j, X (j,x j) := by
  rw [← (slots n).prod_comp (fun i => if fill x w i then (weight n i).elim X C else 1)]
  simp only [Fintype.prod_sum_type, fill, weight, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, map_one, ite_self, Finset.prod_const_one,
    Fintype.prod_unique, one_mul]
  have hpair : (∏ j : Fin n, if x j then X (j,true) else (1 : MvPolynomial (Fin n × Bool) ℤ)) *
      (∏ j : Fin n, if !(x j) then X (j,false) else 1) = ∏ j, X (j,x j) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases x j <;> simp
  rw [← hpair, SignedVerifier.circuit_eval]
  rcases signedWitness_values x w with h | h | h
  · exact False.elim (hs h)
  · simp [h]
  · simp [h, mul_comm]

private theorem sum_clauses (n : ℕ) :
    weightedCNF (clauses n) (fun i => (weight n i).elim X C) = Pstar n := by
  let f (v : Path n) : MvPolynomial (Fin n × Bool) ℤ :=
    C (signedWitness v.1 v.2) * ∏ j, X (j, v.1 j)
  rw [weightedCNF, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := Satisfies (clauses n)) _ (fun _ => by simp) _, ← (pathEquiv n).sum_comp]
  change (∑ v : {v : Path n // signedWitness v.1 v.2 ≠ 0},
    ∏ i, if fill v.val.1 v.val.2 i then (weight n i).elim X C else 1) = _
  simp_rw [fun (v : {v : Path n // signedWitness v.1 v.2 ≠ 0}) => prod_fill v.val.1 v.val.2 v.property]
  change (∑ v : {v : Path n // signedWitness v.1 v.2 ≠ 0}, f v.val) = _
  have hsum : (∑ v : {v : Path n // signedWitness v.1 v.2 ≠ 0}, f v.val) = ∑ v : Path n, f v := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun v : Path n => signedWitness v.1 v.2 ≠ 0))
      (fun _ => by simp) f]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro v _ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
    simp [f,hv]
  rw [hsum, Fintype.sum_prod_type, Pstar, pairedPolynomial]
  simp [f, signedCount_eq_sum_witnesses, Finset.sum_mul]

private theorem width_bound : PolynomiallyBounded width := by
  have hp := SignedVerifier.size_polynomiallyBounded false
  have hm := SignedVerifier.size_polynomiallyBounded true
  have hw := PolynomiallyBounded.id.pow 100
  apply ((PolynomiallyBounded.const 2).add (PolynomiallyBounded.id.add (PolynomiallyBounded.id.add
      (hw.add (hp.add (hm.add (.const 1))))))).of_le
  intro n
  simp [width, Slots]

private theorem clauses_bound : PolynomiallyBounded (fun n => literalCount (clauses n)) := by
  have hp := (PolynomiallyBounded.const 7).mul (SignedVerifier.size_polynomiallyBounded false)
  have hm := (PolynomiallyBounded.const 7).mul (SignedVerifier.size_polynomiallyBounded true)
  apply ((((((PolynomiallyBounded.const 2).add (PolynomiallyBounded.id.mul (.const 4))).add hp).add hm).add
    (.const 4)).add (.const 4)).of_le
  intro n
  have h₁ := literalCount_programClauses_le (constSlot n) (inputs n)
    (SignedVerifier.circuit false n).program (plusSlot n)
  have h₂ := literalCount_programClauses_le (constSlot n) (inputs n)
    (SignedVerifier.circuit true n).program (minusSlot n)
  have hlink (a b : Fin (width n)) (pol : Bool) : literalCount (link a b pol) = 4 := by
    simp [link, literalCount_matchClauses]
  have hmeet := literalCount_meetCNF_const (fun i => link (negatedSlot n i) (wordSlot n i) false) 4
    (fun i => hlink _ _ _)
  have hpin : literalCount (pins (constSlot n)) = 2 := rfl
  simp only [clauses, literalCount_append, hpin, hmeet, Fintype.card_fin, hlink]
  omega

end SignedCNF

section

open VPVNP VPVNP.HardnessCNF MvPolynomial SignedCNF

theorem signed_weightedCNF :
    ∃ (k : ℕ → ℕ) (φ : ∀ n, CNF (k n)) (weights : ∀ n, Projection ℤ (Fin (k n)) (Fin n × Bool)),
      PolynomiallyBounded k ∧ PolynomiallyBounded (fun n => literalCount (φ n)) ∧
      ∀ n, weightedCNF (φ n) (fun i => (weights n i).elim X C) = Pstar n :=
  ⟨width, clauses, weight, width_bound, clauses_bound, sum_clauses⟩

end

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

private theorem sum_squares_le (φ : CNF k) :
    (∑ c : Fin φ.length, φ[c].length ^ 2) ≤ literalCount φ ^ 2 := by
  calc
    _ ≤ ∑ c : Fin φ.length, φ[c].length * literalCount φ := by
      apply Finset.sum_le_sum
      intro c hc
      rw [pow_two, ← sum_lengths]
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun i _ => Nat.zero_le (φ[i].length)) hc)
    _ = _ := by rw [← Finset.sum_mul, sum_lengths, pow_two]

theorem width_le (φ : CNF k) : width φ ≤ k + literalCount φ + literalCount φ ^ 2 := by
  simp only [width, Slot, Occ, PairOcc, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_prod, ← pow_two, sum_lengths, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (sum_squares_le φ) _) _

private theorem rows_length (φ : CNF k) (c : Fin φ.length) :
    (rows φ c).length = 1 + φ[c].length ^ 2 := by
  simp [rows, List.length_flatMap, pow_two, Nat.add_comm]

theorem length_augment_le (φ : CNF k) : (augment φ).length ≤ φ.length + literalCount φ ^ 2 := by
  rw [augment, List.length_flatMap, ← Fin.sum_univ_def]
  simp only [rows_length, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.add_le_add_left (sum_squares_le φ) _

private theorem literalCount_flatMap {A : Type*} (xs : List A) (f : A → CNF k) :
    literalCount (xs.flatMap f) = (xs.map fun a => literalCount (f a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [literalCount] using ih

private theorem pairClause_length_le (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    (pairClause φ c i j).length ≤ 3 := by
  by_cases h : j ≤ i <;> simp [pairClause, h]

private theorem literalCount_rows_le (φ : CNF k) (c : Fin φ.length) :
    literalCount (rows φ c) ≤ φ[c].length + 3 * φ[c].length ^ 2 := by
  change (selectorClause φ c).length + literalCount _ ≤ _
  simp only [selectorClause, List.length_map, List.length_finRange, literalCount_flatMap,
    ← Fin.sum_univ_def]
  apply Nat.add_le_add_left
  have h (i : Fin (φ[c].length)) : literalCount ((List.finRange _).map (pairClause φ c i)) ≤
      φ[c].length * 3 := by
    simp only [literalCount, List.map_map, ← Fin.sum_univ_def]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => pairClause_length_le φ c i j)
  simpa [pow_two, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem literalCount_augment_le (φ : CNF k) :
    literalCount (augment φ) ≤ literalCount φ + 3 * literalCount φ ^ 2 := by
  rw [augment, literalCount_flatMap, ← Fin.sum_univ_def]
  calc
    _ ≤ ∑ c : Fin φ.length, (φ[c].length + 3 * φ[c].length ^ 2) :=
      Finset.sum_le_sum (fun c _ => literalCount_rows_le φ c)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, sum_lengths, ← Finset.mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_squares_le φ)) _

theorem polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (hk : PolynomiallyBounded k) (hL : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => width (φ n)) ∧
      PolynomiallyBounded (fun n => literalCount (augment (φ n))) :=
  ⟨((hk.add hL).add (hL.pow 2)).of_le (fun n => width_le (φ n)),
    (hL.add ((PolynomiallyBounded.const 3).mul (hL.pow 2))).of_le
      (fun n => literalCount_augment_le (φ n))⟩

end ExactOne

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

private theorem countP_eq_one_iff_position {A : Type*} (c : List A) (f : A → Bool) :
    c.countP f = 1 ↔ ∃! j : Fin c.length, f (c)[j] = true := by
  have hc : (List.finRange c.length).map (fun i : Fin c.length => (c)[i]) = c := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have h := countP_finRange_eq_one (fun i : Fin c.length => f (c)[i])
  have eqCount := congrArg (List.countP f) hc
  rw [List.countP_map] at eqCount
  rw [← eqCount]
  exact h

private theorem existsUnique_occ_iff (φ : CNF k) (x : Fin k → Bool) (a : Fin φ.length) :
    (∃! z : Occ φ, z.1 = a ∧ x (φ[z.1][z.2]).1 = (φ[z.1][z.2]).2) ↔
      ∃! i : Fin φ[a].length, x (φ[a][i]).1 = (φ[a][i]).2 := by
  constructor
  · rintro ⟨⟨c, i⟩, ⟨rfl, hi⟩, hu⟩
    refine ⟨i, hi, fun j hj => ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hu ⟨c, j⟩ ⟨rfl, hj⟩)).2
  · rintro ⟨i, hi, hu⟩
    refine ⟨⟨a, i⟩, ⟨rfl, hi⟩, ?_⟩
    rintro ⟨c, j⟩ ⟨rfl, hj⟩
    exact congrArg (Sigma.mk c) (hu j hj)

theorem holds_iff_unique_occurrence (φ : CNF k) (x : Fin k → Bool) :
    Holds φ x ↔ ∀ a : Fin φ.length, ∃! j : Fin (literalCount φ),
      (occurrences φ j).2.1 = a ∧ x (occurrences φ j).1 = (occurrences φ j).2.2 := by
  simp only [Holds, List.forall_mem_iff_get]
  apply forall_congr'
  intro a
  rw [countP_eq_one_iff_position]
  simp only [beq_iff_eq]
  exact (existsUnique_occ_iff φ x a).symm.trans
    (occurrenceIndex φ).existsUnique_congr_right.symm

theorem length_le_literalCount_of_nil_notMem {φ : CNF k} (h : [] ∉ φ) :
    φ.length ≤ literalCount φ := by
  rw [← sum_lengths]
  have hpos (c : Fin φ.length) : 1 ≤ φ[c].length := by
    have hc : φ[c] ≠ [] := fun he => h (he ▸ List.getElem_mem _)
    exact List.length_pos_iff.mpr hc
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpos c)

end ExactOne

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

variable {k : ℕ}

theorem literalCount_normalizeClauses_le (φ : CNF k) :
    literalCount (normalizeClauses φ) ≤ literalCount φ := by
  by_cases h : [] ∈ φ <;> simp [normalizeClauses, h, literalCount]

theorem length_normalizeClauses_le (φ : CNF k) :
    (normalizeClauses φ).length ≤ literalCount φ + 1 := by
  by_cases h : [] ∈ φ
  · simp [normalizeClauses, h]
  · simpa [normalizeClauses, h] using (ExactOne.length_le_literalCount_of_nil_notMem h).trans (Nat.le_succ _)

theorem normalizeClauses_polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (h : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => literalCount (normalizeClauses (φ n))) ∧
      PolynomiallyBounded (fun n => (normalizeClauses (φ n)).length) :=
  ⟨h.of_le (fun n => literalCount_normalizeClauses_le (φ n)),
    (h.add (.const 1)).of_le (fun n => length_normalizeClauses_le (φ n))⟩

end HardnessCNF

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

open Equiv MvPolynomial

theorem permanentPolynomial_eq_sum (R : Type*) [CommSemiring R] (m : ℕ) :
    permanentPolynomial R m = ∑ π : Perm (Fin m), ∏ i, X (i, π i) := by
  exact (Matrix.permanent_transpose (Matrix.of fun i j : Fin m => X (R := R) (i, j))).symm

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp] theorem map_permanentPolynomial (f : R →+* S) (m : ℕ) :
    map f (permanentPolynomial R m) = permanentPolynomial S m := by
  simp only [permanentPolynomial_eq_sum, map_sum, map_prod, map_X]

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R : Type*}

theorem augmentProjection_eval {τ : Type*} [CommSemiring R] (φ : CNF k)
    (w : Projection R (Fin k) τ) (i : Fin (width φ)) :
    (augmentProjection φ w i).elim X C = augmentWeight φ (fun j => (w j).elim X C) i := by
  obtain ⟨s, rfl⟩ := (index φ).surjective i
  cases s <;> simp [augmentProjection, augmentWeight, extendLabels]

private theorem product_augmentWeight [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) (x : Fin (width φ) → Bool) :
    (∏ i, if x i then augmentWeight φ w i else 1) =
      ∏ j, if original φ x j then w j else 1 := by
  rw [← (index φ).prod_comp (fun i => if x i then augmentWeight φ w i else 1),
    Fintype.prod_sum_type]
  simp [augmentWeight, extendLabels, original, data]
  rfl

theorem weightedExactOne_eq_sum [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne φ w =
      ∑ x : {x : Fin k → Bool // Holds φ x}, ∏ i, if x.val i then w i else 1 := by
  rw [weightedExactOne, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem weightedExactOne_augment [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne (augment φ) (augmentWeight φ w) = weightedCNF φ w := by
  have hcnf : weightedCNF φ w =
      ∑ y : {y : Fin k → Bool // Satisfies φ y}, ∏ j, if y.val j then w j else 1 := by
    rw [weightedCNF, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [weightedExactOne_eq_sum, hcnf]
  rw [← (solutionsEquiv φ).sum_comp (fun y => ∏ j, if y.val j then w j else 1)]
  exact Finset.sum_congr rfl fun x _ => product_augmentWeight φ w x.val

end ExactOne

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R τ : Type*}

theorem holds_pad_iff (φ : CNF k) (x : Fin (k + 1) → Bool) :
    Holds (pad φ) x ↔ x (Fin.last k) = false ∧ Holds φ (fun i => x i.castSucc) := by
  cases hx : x (Fin.last k) <;>
    simp [Holds, pad, List.countP_map, Function.comp_def, hx]

theorem weightedExactOne_pad [CommSemiring R] (φ : CNF k) (w : Fin (k + 1) → R) :
    weightedExactOne (pad φ) w = weightedExactOne φ (fun i => w i.castSucc) := by
  let e := Fin.snocEquiv (n := k) (fun _ => Bool)
  unfold weightedExactOne
  rw [← e.sum_comp (fun x => if Holds (pad φ) x then ∏ i, if x i then w i else 1 else 0),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [holds_pad_iff, e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc,
    Bool.true_eq_false, false_and, ite_false, if_false, Finset.sum_const_zero, zero_add, true_and]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Holds φ x
  · simp [hx, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
  · simp [hx]

theorem weightedExactOne_padProjection [CommSemiring R] (φ : CNF k) (w : Projection R (Fin k) τ) :
    weightedExactOne (pad φ) (fun i => (padProjection w i).elim X C) =
      weightedExactOne φ (fun i => (w i).elim X C) := by
  simp [weightedExactOne_pad, padProjection]

end ExactOne

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.map_hamiltonianCyclePolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial
open scoped Classical

private theorem cycle_relabel {α β : Type*} (e : α ≃ β) {π : Equiv.Perm α}
    (h : π.IsCycleOn Set.univ) : (e.permCongr π).IsCycleOn Set.univ := by
  refine ⟨(e.permCongr π).bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨i, hi⟩ := h.2 (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y))
  refine ⟨i, ?_⟩
  change (e.permCongrHom π ^ i) x = y
  rw [← map_zpow]
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]

theorem hamiltonian_projection_on_allowed {V R τ : Type*} [Fintype V] [CommRing R] {m : ℕ}
    (e : Fin m ≃ V) (hm : 0 < m) (ok : V → V → Prop) (w : V → V → τ ⊕ R) :
    ∃ ψ : Projection R (Fin m × Fin m) τ, ψ.hom (hamiltonianCyclePolynomial R m) =
      ∑ π : {π : Equiv.Perm V // π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)},
        ∏ i, (w i (π.val i)).elim X C := by
  classical
  let ψ : Projection R (Fin m × Fin m) τ := fun (i,j) =>
    if ok (e i) (e j) then w (e i) (e j) else .inr 0
  let good (π : Equiv.Perm V) := π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)
  let weight (π : Equiv.Perm V) := ∏ i, (w i (π i)).elim (X (R := R)) C
  refine ⟨ψ, ?_⟩
  change ψ.hom (hamiltonianCyclePolynomial R m) = ∑ π : {π // good π}, weight π.val
  rw [← Finset.sum_subtype (Finset.univ.filter good) (by simp) weight, Finset.sum_filter,
    ← e.permCongr.sum_comp (fun π => if good π then weight π else 0)]
  simp only [hamiltonianCyclePolynomial, spanningCycles, map_sum, Finset.sum_filter,
    hm, true_and]
  apply Finset.sum_congr rfl
  intro π _
  have hc : (e.permCongr π).IsCycleOn Set.univ ↔ π.IsCycleOn Set.univ := by
    constructor
    · intro hc
      have hr := cycle_relabel e.symm hc
      change (e.permCongr.symm (e.permCongr π)).IsCycleOn Set.univ at hr
      rw [Equiv.symm_apply_apply] at hr
      exact hr
    · exact cycle_relabel e
  by_cases hcycle : π.IsCycleOn Set.univ
  · simp only [hcycle, ite_true, if_true, good, hc, true_and, map_prod]
    by_cases hok : ∀ i, ok i (e.permCongr π i)
    · rw [ite_eq_left hok]
      dsimp only [weight]
      rw [← e.prod_comp (fun i => (w i (e.permCongr π i)).elim X C)]
      apply Finset.prod_congr rfl
      intro i _
      have hi : ok (e i) (e (π i)) := by simpa using hok (e i)
      simp [Projection.hom, ψ, hi]
    · rw [ite_eq_right hok]
      obtain ⟨v, hv⟩ := not_forall.mp hok
      apply Finset.prod_eq_zero (Finset.mem_univ (e.symm v))
      have hi : ¬ok v (e (π (e.symm v))) := hv
      simp [Projection.hom, ψ, hi]
  · simp [hcycle, good, hc]

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open MvPolynomial Equiv
open scoped Classical

variable {R τ : Type*} [CommSemiring R] {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool)

theorem product_cycleOfAssignment (w : Projection R (Fin k) τ) (x : Fin k → Bool)
    (hx : Exact occ x) :
    (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ i, if x i then (w i).elim X C else 1 := by
  classical
  let S : Finset (Vertex k h c) := Finset.univ.image Vertex.sep
  have toS : (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ v ∈ S, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro v _ hv
    cases v with
    | sep i => exact False.elim (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | endpoint | buffer | port | clause => simp [arcWeight]
  rw [toS, show S = _ from rfl, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro i _
    cases hi : x i <;> simp [nextVertex, hi, arcWeight]
  · exact fun _ _ _ _ he => Vertex.sep.inj he

section

variable {S : Type*} [CommRing S]

theorem weightedProjectionSlots (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * h + 4) + c) × Fin (k * (3 * h + 4) + c)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * h + 4) + c)) =
        ∑ x : {x : Fin k → Bool // Exact occ x}, ∏ i, if x.val i then (w i).elim X C else 1 := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_vertex k h c)).symm
  have hm : 0 < k * (3 * h + 4) + c := Nat.add_pos_left (Nat.mul_pos hk (by omega)) _
  obtain ⟨ψ, he⟩ := hamiltonian_projection_on_allowed e hm (Allowed occ) (arcWeight w)
  refine ⟨ψ, he.trans ?_⟩
  symm
  let aweight (x : {x : Fin k → Bool // Exact occ x}) :=
    ∏ i, if x.val i then (w i).elim X C else 1
  let cweight (π : Admissible occ) := ∏ v, (arcWeight w v (π.val v)).elim X C
  refine @Fintype.sum_equiv _ _ _ ?_ ?_ _ (assignmentsEquiv occ hk) aweight cweight ?_
  intro x
  exact (product_cycleOfAssignment occ w x.val x.2).symm

theorem weighted_projection (φ : HardnessCNF.CNF k) (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length) ×
        Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) =
        ExactOne.weightedExactOne φ (fun i => (w i).elim X C) := by
  obtain ⟨ψ, he⟩ := weightedProjectionSlots (ExactOne.occurrences φ) hk w
  refine ⟨ψ, he.trans ?_⟩
  rw [ExactOne.weightedExactOne_eq_sum]
  let e : {x : Fin k → Bool // Exact (ExactOne.occurrences φ) x} ≃
      {x : Fin k → Bool // ExactOne.Holds φ x} := Equiv.subtypeEquivRight (fun x => (ExactOne.holds_iff_unique_occurrence φ x).symm)
  let wt (x : Fin k → Bool) : MvPolynomial τ S := ∏ i, if x i then (w i).elim X C else 1
  exact Fintype.sum_equiv e (fun x => wt x.val) (fun x => wt x.val) fun _ => rfl

end

end HCGadget

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

theorem degrees_eq_full_iff (f : V → V) :
    (∑ i, Finsupp.single (f i) 1) = fullDegree V ↔ Function.Bijective f := by
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro j
    by_contra! hmiss
    have hj := DFunLike.congr_fun h j
    simp [Finsupp.finsetSum_apply, hmiss] at hj
  · intro hf
    exact (Equiv.ofBijective f hf).sum_comp (fun j => Finsupp.single j 1)

omit [Fintype V] [DecidableEq V] in
theorem prod_monomials {I : Type*} (s : Finset I) (d : I → V →₀ ℕ) (a : I → R) :
    (∏ i ∈ s, monomial (d i) (a i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

theorem coeff_rowProduct (M : Matrix V V R) : (rowProduct M).coeff (fullDegree V) = M.permanent := by
  classical
  simp only [rowProduct, Fintype.prod_sum, C_mul_X_eq_monomial, prod_monomials, coeff_sum,
    coeff_monomial, degrees_eq_full_iff]
  rw [← Finset.sum_filter]
  have hsub := Finset.sum_subtype (p := Function.Bijective (α := V) (β := V))
    (F := inferInstance)
    (Finset.univ.filter Function.Bijective) (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
    (fun f : V → V => ∏ i, M i (f i))
  rw [hsub]
  calc
    _ = ∑ e : Equiv.Perm V, ∏ i, M i (e i) :=
      Equiv.bijectiveEquiv.sum_comp (fun e : Equiv.Perm V => ∏ i, M i (e i))
    _ = M.permanent := Matrix.permanent_transpose M

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

theorem equalityRows_eq_prod (b A B : R) :
    equalityRows b A B = ∏ i : Fin 3,
      ((∑ j : Fin 3, C (equalityMatrix b i j) * X j) + C (![A, B, 0] i)) := by
  rw [Fin.prod_univ_three]
  simp [equalityRows, equalityMatrix, Fin.sum_univ_three, sub_eq_add_neg]

private theorem eq_fullDegree_three (d : Fin 3 →₀ ℕ) :
    d = fullDegree (Fin 3) ↔ d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₀, h₁, h₂⟩
    ext j
    fin_cases j <;> simpa

theorem coeff_equalityRows (b A B : R) (hb : -2 * b = 1) (i₀ i₁ : Bool) :
    ((if i₀ then X 0 else 1) * (if i₁ then X 1 else 1) *
      equalityRows b A B).coeff (fullDegree (Fin 3)) =
      if i₀ then (if i₁ then A * B else 0) else (if i₁ then 0 else 1) := by
  cases i₀ <;> cases i₁ <;>
    simp only [Bool.false_eq_true, ite_false, if_false, ite_true, if_true, one_mul, mul_one] <;>
    simp only [equalityRows, X, C_apply, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
      monomial_mul_monomial, MvPolynomial.coeff_add, LinearMap.neg_apply, coeff_neg, coeff_monomial, eq_fullDegree_three,
      Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply] <;>
    simp (config := { decide := true })
  · calc
      _ = -2 * b := by ring
      _ = 1 := hb
  all_goals ring

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open scoped BigOperators

variable {k m : ℕ}

private theorem ringChoice_step (b : RingRow k m → Bool)
    (hb : Function.Bijective fun u => ringTarget u (b u))
    (v : Fin k) (j : Fin (m + 1)) :
    b (v, j.succ) = b (v, j.castSucc) := by
  cases hj : b (v, j.castSucc) <;> cases hs : b (v, j.succ)
  · rfl
  · obtain ⟨⟨v', i⟩, hi⟩ := hb.2 (v, j.succ)
    have hv : v' = v := congrArg Prod.fst hi
    subst v'
    have hc := congrArg Prod.snd hi
    cases h : b (v, i) with
    | false =>
      have e : i = j.succ := by simpa [ringTarget, h] using hc
      rw [e, hs] at h
      contradiction
    | true =>
      have e : i + 1 = j.castSucc + 1 := by simpa [ringTarget, h, Fin.coeSucc_eq_succ] using hc
      rw [add_right_cancel e, hj] at h
      contradiction
  · have e := hb.1 (a₁ := (v, j.castSucc)) (a₂ := (v, j.succ))
        (by simp [ringTarget, hj, hs, Fin.coeSucc_eq_succ])
    exact (Fin.castSucc_lt_succ.ne (congrArg Prod.snd e)).elim
  · rfl

theorem ringTarget_bijective_iff (b : RingRow k m → Bool) :
    (Function.Bijective fun u => ringTarget u (b u)) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  constructor
  · intro hb v j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (ringChoice_step b hb v j).trans ih
  · intro h
    constructor
    · rintro ⟨v, i⟩ ⟨w, j⟩ he
      have hw : v = w := congrArg Prod.fst he
      subst w
      have hc := congrArg Prod.snd he
      cases hv : b (v, 0) <;> simpa [ringTarget, h v i, h v j, hv] using hc
    · rintro ⟨v, i⟩
      cases hv : b (v, 0) with
      | false => exact ⟨(v, i), by simp [ringTarget, h v i, hv]⟩
      | true => exact ⟨(v, i - 1), by simp [ringTarget, h v (i - 1), hv]⟩

theorem ringDegrees_eq_full_iff (b : RingRow k m → Bool) :
    (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  rw [degrees_eq_full_iff, ringTarget_bijective_iff]

open scoped Classical in

theorem sum_ring_choices {A : Type*} [AddCommMonoid A] (weight : (RingRow k m → Bool) → A) :
    (∑ b, if (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m)
      then weight b else 0) = ∑ x : Fin k → Bool, weight (fun u => x u.1) := by
  simp_rw [ringDegrees_eq_full_iff]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun b : RingRow k m → Bool =>
    ∀ v j, b (v, j) = b (v, 0)) _ (by simp)]
  exact (ringChoicesEquiv k m).symm.sum_comp (fun b => weight b.val) |>.symm

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} (occ : Fin m → Fin k × Fin c × Bool)

theorem markedPort_eq_some (u : RingRow k m) (a : Bool) (g : Fin m) :
    markedPort occ u a = some g ↔ u = markedPosition occ g ∧ a = (occ g).2.2 := by
  rcases u with ⟨v, j⟩
  by_cases h : j.val < m
  · let z : Fin m := ⟨j.val, h⟩
    simp only [markedPort, h, dite_true]
    change (if (occ z).1 = v ∧ a = (occ z).2.2 then some z else none) = some g ↔ _
    split_ifs with hz
    · constructor
      · rintro hg
        obtain rfl := Option.some.inj hg
        exact ⟨Prod.ext hz.1.symm (Fin.ext rfl), hz.2⟩
      · rintro ⟨hpos, _⟩
        congr 1
        exact Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
    · simp
      intro hpos hbit
      have he : z = g := Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
      exact hz ⟨he ▸ (congrArg Prod.fst hpos).symm, he ▸ hbit⟩
  · simp [markedPort, h]
    intro hpos _
    have := congrArg (fun u : RingRow k m => u.2.val) hpos
    change j.val = g.val at this
    omega

theorem ringEntry_ne (u : RingRow k m) : ringEntry occ u false ≠ ringEntry occ u true := by
  intro he
  cases h₀ : markedPort occ u false with
  | none =>
    cases h₁ : markedPort occ u true with
    | none =>
      simp [ringEntry, h₀, h₁, ringTarget] at he
      have hz : (0 : Fin (m + 2)) = 1 := add_left_cancel (a := u.2)
        (by simpa using congrArg Prod.snd he)
      exact zero_ne_one hz
    | some g => simp [ringEntry, h₀, h₁] at he
  | some g =>
    cases h₁ : markedPort occ u true with
    | none => simp [ringEntry, h₀, h₁] at he
    | some z =>
      have eq : g = z := by simpa [ringEntry, h₀, h₁] using he
      subst z
      have ha := (markedPort_eq_some occ _ _ _).mp h₀
      have hb := (markedPort_eq_some occ _ _ _).mp h₁
      exact Bool.false_ne_true (ha.2.trans hb.2.symm)

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators Classical

theorem coeff_ring_clause_columns {k m c : ℕ} {R : Type*} [CommSemiring R]
    (a : RingRow k m → Bool) :
    ((∏ u : RingRow k m, (X (.inl (ringTarget u (a u))) : MvPolynomial (Exterior k m c) R)) *
      ∏ z : Fin c, (X (Sum.inr z) : MvPolynomial (Exterior k m c) R)).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  let f : Exterior k m c → Exterior k m c := Sum.map (fun u => ringTarget u (a u)) id
  erw [← Fintype.prod_sum_type (fun u => (X (f u) : MvPolynomial (Exterior k m c) R))]
  simp only [X, prod_monomials, Finset.prod_const_one, coeff_monomial,
    degrees_eq_full_iff, f, Sum.map_bijective, Function.bijective_id, and_true,
    ringTarget_bijective_iff]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

variable {U G A : Type*} [Fintype U] [Fintype G] [CommMonoid A]

theorem prod_optional_ports (pick : U → Option G) (pos : G → U) (active : G → Bool)
    (hf : ∀ u g, pick u = some g ↔ u = pos g ∧ active g = true) (w : G → A) :
    (∏ u, (pick u).elim 1 w) = ∏ g, if active g then w g else 1 := by
  classical
  calc
    _ = ∏ u, ∏ g, if pick u = some g then w g else 1 := by
      apply Finset.prod_congr rfl
      intro u _
      cases h : pick u <;> simp
    _ = ∏ g, ∏ u, if u = pos g ∧ active g = true then w g else 1 := by
      simp_rw [hf]
      exact Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro g _
      cases active g <;> simp

theorem prod_clause_ports [DecidableEq G] (pick : U → G) (owner : G → U)
    (howner : ∀ u, owner (pick u) = u) (w : G → A) :
    (∏ u, w (pick u)) = ∏ g, if pick (owner g) = g then w g else 1 := by
  classical
  have hport (u : U) (g : G) : some (pick u) = some g ↔ u = owner g ∧ decide (pick (owner g) = g) = true := by
    simp only [Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro rfl
      simp [howner]
    · rintro ⟨rfl, h⟩
      exact h
  simpa using prod_optional_ports (fun u => some (pick u)) owner
    (fun g => decide (pick (owner g) = g)) hport w

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

theorem prod_ringWeight {k m : ℕ} {R : Type*} [CommMonoid R] (w : Fin k → R)
    (a : RingRow k m → Bool) (x : Fin k → Bool) (hx : ∀ v j, a (v, j) = x v) :
    (∏ u, ringWeight w u (a u)) = ∏ v, if x v then w v else 1 := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  let j₀ : Fin (m + 2) := ⟨m, by omega⟩
  rw [Finset.prod_eq_single_of_mem j₀ (Finset.mem_univ _)]
  · cases hv : x v <;> simp [ringWeight, ringLabel, hx, hv, j₀]
  · intro j _ hj
    have hval : j.val ≠ m := fun he => hj (Fin.ext he)
    simp [ringWeight, ringLabel, hval]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommSemiring R]
variable (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)

private theorem restore_ring_columns :
    directProduct (R := R) occ a *
        (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) =
      ∏ u, X (.inl (ringTarget u (a u))) := by
  let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
  have hp (u : RingRow k m) (g : Fin m) :
      markedPort occ u (a u) = some g ↔ u = markedPosition occ g ∧ active g = true := by
    rw [markedPort_eq_some]
    simp only [active, decide_eq_true_eq]
    exact and_congr_right (fun h => h ▸ Iff.rfl)
  have hr := prod_optional_ports (fun u => markedPort occ u (a u)) (markedPosition occ)
    active hp (fun g => (X (ringExit occ g) : MvPolynomial (Exterior k m c) R))
  simp only [active, decide_eq_true_eq] at hr
  rw [← hr, directProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  cases h : markedPort occ u (a u) with
  | none => simp
  | some g =>
    obtain ⟨hpos, hbit⟩ := (markedPort_eq_some occ u (a u) g).mp h
    simp [ringExit, ← hpos, ← hbit]

theorem matched_exterior_columns (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ u, X (.inl (ringTarget u (a u)))) * ∏ z : Fin c, X (.inr z) := by
  have hsplit :
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) *
        (∏ g, if y (occ g).2.1 = g then (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R)
          else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    by_cases h : a (markedPosition occ g) = (occ g).2.2
    · simp [h, (hmatch g).mp h]
    · simp [h, mt (hmatch g).mpr h]
  have hc := prod_clause_ports y (fun g => (occ g).2.1) hy
    (fun g => (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R))
  rw [hsplit, ← mul_assoc, restore_ring_columns, ← hc]
  simp [clauseExit, hy]

theorem coeff_exterior_matched (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    (directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1)).coeff
      (fullDegree (Exterior k m c)) = if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  rw [matched_exterior_columns occ a y hy hmatch, coeff_ring_clause_columns]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open HardnessCNF ExactOne

variable {k m c : ℕ}

private theorem unique_in_clause (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) (hy : compatible occ x y) (a : Fin c) :
    ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2 := by
  refine ⟨y a, ⟨hy.1 a, (hy.2 _).mp ?_⟩, ?_⟩
  · exact congrArg y (hy.1 a)
  · rintro j ⟨hj, h⟩
    have hs := (hy.2 j).mpr h
    simpa [selected, hj] using hs.symm

private theorem unique_selection (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool)
    (h : ∀ a, ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) :
    ∃! y, compatible occ x y := by
  classical
  choose y hy hu using h
  have hcomp : compatible occ x y := by
    refine ⟨fun a => (hy a).1, fun j => ?_⟩
    constructor
    · intro hj
      have ha := (hy (occ j).2.1).2
      rwa [hj] at ha
    · intro hj
      exact (hu (occ j).2.1 j ⟨rfl, hj⟩).symm
  refine ⟨y, hcomp, ?_⟩
  intro z hz
  funext a
  apply hu a (z a)
  exact ⟨hz.1 a, (hz.2 _).mp (congrArg z (hz.1 a))⟩

open scoped Classical in

theorem sum_clause_choices {R : Type*} [CommSemiring R]
    (φ : CNF k) (x : Fin k → Bool) (weight : R) :
    (∑ y : Fin φ.length → Fin (literalCount φ),
      if (∀ a, (occurrences φ (y a)).2.1 = a) ∧
          (∀ j, y (occurrences φ j).2.1 = j ↔ x (occurrences φ j).1 = (occurrences φ j).2.2)
      then weight else 0) = if Holds φ x then weight else 0 := by
  classical
  trans (∑ y, if compatible (occurrences φ) x y then weight else 0)
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : compatible (occurrences φ) x y <;>
      simp only [compatible, ownerOK, selected] at hy ⊢ <;> simp [hy]
  by_cases h : Holds φ x
  · obtain ⟨y, hy, hu⟩ := unique_selection (occurrences φ) x ((holds_iff_unique_occurrence φ x).mp h)
    have eq_choice (z : Fin φ.length → Fin (literalCount φ)) :
        compatible (occurrences φ) x z ↔ z = y := ⟨hu z, fun hz => hz ▸ hy⟩
    simp [eq_choice, h]
  · have no_choice (y : Fin φ.length → Fin (literalCount φ)) :
        ¬ compatible (occurrences φ) x y := fun hy =>
      h ((holds_iff_unique_occurrence φ x).mpr (unique_in_clause _ _ y hy))
    simp [no_choice, h]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommSemiring R] {k m c : ℕ}

theorem ringEntry_product (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    (∏ u, sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) =
      C (directProduct (R := R) occ a) *
        ∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (g, (0 : Fin 3)) else 1 := by
  let pick (u : RingRow k m) := markedPort occ u (a u)
  let direct (u : RingRow k m) : MvPolynomial (Exterior k m c) R :=
    if (pick u).isSome then 1 else X (.inl (ringTarget u (a u)))
  let port (g : Fin m) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) := X (g, 0)
  have entry (u : RingRow k m) :
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u))) =
        C (direct u) * (pick u).elim 1 port := by
    cases hp : markedPort occ u (a u) <;> simp [pick, direct, port, ringEntry, hp]
  have hpick (u : RingRow k m) (g : Fin m) :
      pick u = some g ↔ u = markedPosition occ g ∧ decide (a (markedPosition occ g) = (occ g).2.2) = true := by
    simp only [pick, decide_eq_true_eq, markedPort_eq_some]
    exact and_congr_right fun he => he ▸ Iff.rfl
  rw [Finset.prod_congr rfl (fun u _ => entry u), Finset.prod_mul_distrib, ← map_prod]
  congr 1
  simpa [port] using prod_optional_ports pick (markedPosition occ)
    (fun g => decide (a (markedPosition occ g) = (occ g).2.2)) hpick port

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]
variable (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R) (b : R)

private theorem equalityMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (i j : Fin 3) :
    f (equalityMatrix b i j) = equalityMatrix (f b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem interiorRow (g : Fin m) (i : Fin 3) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inl (g, i)) v) * X v) =
      rename (Prod.mk g)
        ((∑ j : Fin 3, C (equalityMatrix (C b) i j) * X j) +
          C (![X (ringExit occ g), X (clauseExit occ g), 0] i)) := by
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_mul, rename_C, rename_X,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [graphMatrix, graphLabels, apply_ite, ite_mul, equalityMatrix_map]
  · fin_cases i <;> simp [graphMatrix, graphLabels, apply_ite, ite_mul]

private theorem ringRow (u : RingRow k m) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inl u)) v) * X v) =
      ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a)) := by
  have e (v : Vertex k m c) :
      graphMatrix occ w b (.inr (.inl u)) v =
        (if v = ringEntry occ u true then ringWeight w u true else 0) +
        (if v = ringEntry occ u false then ringWeight w u false else 0) := by
    by_cases h : v = ringEntry occ u false
    · subst v
      simp [graphMatrix, graphLabels, ringWeight, ringEntry_ne]
    · by_cases ht : v = ringEntry occ u true <;>
        simp [graphMatrix, graphLabels, h, ht, ringWeight, (ringEntry_ne occ u).symm]
  simp only [e, Fintype.sum_bool, map_add, add_mul, Finset.sum_add_distrib, apply_ite C,
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true, map_mul,
    sumAlgEquiv_C_inl]

private theorem clauseRow (a : Fin c) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inr a)) v) * X v) =
      ∑ g : Fin m, if (occ g).2.1 = a then X (g, 1) else 0 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, map_add, map_sum, map_mul,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  simp only [graphMatrix, graphLabels, Sum.elim_inr, id_eq, map_zero, zero_mul, Finset.sum_const_zero,
    add_zero]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : (occ g).2.1 = a <;> simp [hg, apply_ite, ite_mul]

theorem rowProduct_split :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      (∏ g, rename (Prod.mk g)
        (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
      (∏ u : RingRow k m, ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a))) *
      (∏ a : Fin c, ∑ g, if (occ g).2.1 = a then X (g, 1) else 0) := by
  rw [rowProduct, map_prod]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, interiorRow, ringRow,
    clauseRow, equalityRows_eq_prod, map_prod, mul_assoc]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {G J V R : Type*} [CommSemiring R]

private theorem blockDegrees_apply [Fintype G] (d : G → J →₀ ℕ) (g : G) (j : J) :
    (∑ i, (d i).mapDomain (Prod.mk i)) (g, j) = d g j := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single g]
  · exact Finsupp.mapDomain_apply (Prod.mk_right_injective g) _ _
  · intro i _ hi
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact hi (congrArg Prod.fst he)
  · simp

private theorem blockDegrees_eq_full_iff [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] (d : G → J →₀ ℕ) :
    (∑ i, (d i).mapDomain (Prod.mk i)) = fullDegree (G × J) ↔ d = fun _ => fullDegree J := by
  constructor
  · intro h
    funext g
    ext j
    simpa only [blockDegrees_apply, fullDegree_apply] using DFunLike.congr_fun h (g, j)
  · rintro rfl
    ext ⟨g, j⟩
    simp only [blockDegrees_apply, fullDegree_apply]

theorem coeff_fullDegree_prod_rename [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]
    (f : G → MvPolynomial J R) :
    (∏ g, rename (Prod.mk g) (f g)).coeff (fullDegree (G × J)) =
      ∏ g, (f g).coeff (fullDegree J) := by
  classical
  have hexp (g : G) : rename (Prod.mk g) (f g) =
      ∑ d ∈ (f g).support, monomial (d.mapDomain (Prod.mk g)) ((f g).coeff d) := by
    conv_lhs => rw [(f g).as_sum, map_sum]
    simp only [rename_monomial]
  simp only [hexp, Finset.prod_univ_sum, prod_monomials, coeff_sum, coeff_monomial,
    blockDegrees_eq_full_iff, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨g, hg⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ g) hg).symm

theorem coeff_fullDegree_sum [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (p : MvPolynomial (J ⊕ V) R) :
    p.coeff (fullDegree (J ⊕ V)) =
      ((sumAlgEquiv R J V p).coeff (fullDegree J)).coeff (fullDegree V) := by
  change p.coeff (fullDegree (J ⊕ V)) =
    (AddMonoidAlgebra.domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp p).coeff
      (fullDegree J, fullDegree V)
  rw [AddMonoidAlgebra.coeff_domCongr]
  congr 1
  ext (j | v) <;> simp only [fullDegree_apply, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

theorem coeff_portProduct {m : ℕ} (b : R) (hb : -2 * b = 1) (A B : Fin m → R)
    (active picked : Fin m → Bool) :
    ((∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
      (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
      (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)).coeff
        (fullDegree (Fin m × Fin 3)) =
      if ∀ g, active g = picked g then ∏ g, if active g then A g * B g else 1 else 0 := by
  let localRows (g : Fin m) : MvPolynomial (Fin 3) R :=
    (if active g then X 0 else 1) * (if picked g then X 1 else 1) * equalityRows b (A g) (B g)
  have hprod :
      (∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
        (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
        (∏ g, if picked g then X (g, (1 : Fin 3)) else 1) =
      ∏ g, rename (Prod.mk g) (localRows g) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    cases ha : active g <;> cases hp : picked g <;> simp [localRows, ha, hp, mul_comm, mul_left_comm, mul_assoc]
  rw [hprod, coeff_fullDegree_prod_rename]
  simp only [localRows, coeff_equalityRows b _ _ hb]
  by_cases h : ∀ g, active g = picked g
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro g _
    rw [h g]
    cases picked g <;> rfl
  · rw [ite_eq_right h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ g)
    cases ha : active g <;> cases hp : picked g <;> simp_all

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

theorem rowProduct_eq_expandedSum (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      ∑ a : RingRow k m → Bool, ∑ y : Fin c → Fin m, expandedTerm occ w b a y := by
  rw [rowProduct_split]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, expandedTerm]
  exact Finset.sum_comm

private theorem rearrange {A : Type*} [CommMonoid A] (g s d v z : A) :
    g * (s * (d * v)) * z = (s * d) * (g * v * z) := by ac_rfl

theorem coeff_expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    (expandedTerm occ w b a y).coeff (fullDegree (Interior m)) =
      if ownerOK occ y ∧
        (∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) then
        C (∏ u, ringWeight w u (a u)) *
          (directProduct occ a * ∏ g, if a (markedPosition occ g) = (occ g).2.2
            then X (ringExit occ g) * X (clauseExit occ g) else 1)
      else 0 := by
  by_cases hy : ownerOK occ y
  · let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
    let picked (g : Fin m) := decide (y (occ g).2.1 = g)
    let scalar : MvPolynomial (Exterior k m c) R := C (∏ u, ringWeight w u (a u)) * directProduct occ a
    have hclause :
        (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0) =
          (∏ g, if picked g then X (g, (1 : Fin 3)) else 1 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      have own (i : Fin c) := hy i
      simp only [own, ite_true, if_true, picked, decide_eq_true_eq]
      exact prod_clause_ports y (fun g => (occ g).2.1) hy
        (fun g => (X (g, 1) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)))
    have hweight :
        (∏ u, C (C (ringWeight w u (a u)))) =
          (C (C (∏ u, ringWeight w u (a u))) :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      simp only [map_prod]
    have he :
        expandedTerm occ w b a y =
          C scalar * ((∏ g, rename (Prod.mk g)
            (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
            (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
            (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)) := by
      rw [expandedTerm, Finset.prod_mul_distrib, hweight, ringEntry_product, hclause]
      simp only [scalar, map_mul, active, decide_eq_true_eq]
      exact rearrange _ _ _ _ _
    have hb' : -2 * (C b : MvPolynomial (Exterior k m c) R) = 1 := by
      simpa [map_ofNat] using congrArg (C (σ := Exterior k m c)) hb
    have hagree : (∀ g, active g = picked g) ↔
        ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g := by
      simp [active, picked]
    rw [he, coeff_C_mul, coeff_portProduct _ hb']
    simp only [hagree, active, decide_eq_true_eq, hy, true_and, scalar]
    split_ifs <;> simp [mul_assoc]
  · have hbad : ∃ i, (occ (y i)).2.1 ≠ i := not_forall.mp hy
    obtain ⟨i, hi⟩ := hbad
    have hzero :
        (∏ j, if (occ (y j)).2.1 = j then X (y j, (1 : Fin 3)) else 0 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [expandedTerm, hzero, hy]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.map_permanentPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

theorem permanent_submatrix_equiv_self {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommSemiring R] (e : I ≃ J) (M : Matrix J J R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro π
  apply Fintype.prod_equiv e
  intro i
  simp

theorem exists_permanent_label_projection {V σ F : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring F] {n : ℕ} (hn : Fintype.card V = n) (label : V → V → σ ⊕ F) :
    ∃ φ : Projection F (Fin n × Fin n) σ, φ.hom (permanentPolynomial F n) =
      (Matrix.of fun i j => (label i j).elim X C).permanent := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let φ : Projection F (Fin n × Fin n) σ := fun ij => label (e ij.1) (e ij.2)
  refine ⟨φ, ?_⟩
  let M : Matrix V V (MvPolynomial σ F) := Matrix.of fun i j => (label i j).elim X C
  calc
    φ.hom (permanentPolynomial F n) = (M.submatrix e e).permanent := by
      simp [permanentPolynomial, Matrix.permanent, Projection.hom, φ, M]
    _ = M.permanent := permanent_submatrix_equiv_self e M

variable {k m c : ℕ}

private theorem map_equalityMatrix {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (b : F) (i j : Fin 3) : h (equalityMatrix b i j) = equalityMatrix (h b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem map_ringLabel {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (u : RingRow k m) (a : Bool) :
    (ringLabel (F := F) u a).map id h = ringLabel u a := by
  unfold ringLabel
  split <;> simp

theorem map_graphLabels {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (occ : Fin m → Fin k × Fin c × Bool) (b : F) (u v : Vertex k m c) :
    (graphLabels occ b u v).map id h = graphLabels occ (h b) u v := by
  rcases u with ⟨g, i⟩ | (x | a)
  · rcases v with ⟨g', j⟩ | y
    · simp [graphLabels, apply_ite h, map_equalityMatrix]
    · simp [graphLabels, apply_ite h]
  · simp only [graphLabels]
    split
    · exact map_ringLabel h x false
    · split
      · exact map_ringLabel h x true
      · simp
  · rcases v with ⟨g, j⟩ | y <;> simp [graphLabels, apply_ite h]

theorem card_graphVertex (k m c : ℕ) :
    Fintype.card (Vertex k m c) = 3 * m + k * (m + 2) + c := by
  simp only [Vertex, Interior, Exterior, RingRow, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

theorem weightedLabelsProjection {F σ : Type*} [CommRing F]
    (occ : Fin m → Fin k × Fin c × Bool) (w : Projection F (Fin k) σ) (b : F) :
    ∃ φ : Projection F
        (Fin (3 * m + k * (m + 2) + c) × Fin (3 * m + k * (m + 2) + c)) σ,
      φ.hom (permanentPolynomial F (3 * m + k * (m + 2) + c)) =
        (graphMatrix occ (fun i => (w i).elim X C) (C b)).permanent := by
  let label (u v : Vertex k m c) : σ ⊕ F := (graphLabels occ b u v).elim w Sum.inr
  obtain ⟨φ, hp⟩ := exists_permanent_label_projection (card_graphVertex k m c) label
  refine ⟨φ, hp.trans ?_⟩
  congr 1
  ext u v
  simp only [Matrix.of_apply, graphMatrix, ← map_graphLabels (C : F →+* MvPolynomial σ F),
    label]
  cases graphLabels occ b u v <;> rfl

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial HardnessCNF ExactOne
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

private theorem coeff_both_blocks (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    ((expandedTerm occ w b a y).coeff (fullDegree (Interior m))).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then
        if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
      else 0 := by
  rw [coeff_expandedTerm occ w b hb]
  split
  next h =>
    rw [coeff_C_mul, coeff_exterior_matched occ a y h.1 h.2]
    have h' : compatibleChoices occ a y := h
    rw [ite_eq_left h']
    split_ifs <;> simp
  next h =>
    have h' : ¬ compatibleChoices occ a y := h
    simp [h']

theorem permanent_graph_eq_weighted (φ : CNF k) (w : Fin k → R) (b : R) (hb : -2 * b = 1) :
    (graphMatrix (occurrences φ) w b).permanent = weightedExactOne φ w := by
  let occ := occurrences φ
  let W (a : RingRow k (literalCount φ) → Bool) := ∑ y : Fin φ.length → Fin (literalCount φ),
    if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
  rw [← coeff_rowProduct, coeff_fullDegree_sum, rowProduct_eq_expandedSum]
  simp only [coeff_sum, coeff_both_blocks _ w b hb]
  calc
    _ = ∑ a : RingRow k (literalCount φ) → Bool,
        if (∑ u, Finsupp.single (ringTarget u (a u)) 1) = fullDegree (RingRow k (literalCount φ))
        then W a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : ∀ v j, a (v, j) = a (v, 0) <;> simp [ringDegrees_eq_full_iff, h, W, occ]
    _ = ∑ x : Fin k → Bool, W (fun u => x u.1) := sum_ring_choices W
    _ = _ := by
      unfold weightedExactOne
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [W]
      rw [prod_ringWeight w (fun u : RingRow k (literalCount φ) => x u.1) x (fun _ _ => rfl)]
      convert! sum_clause_choices φ x (∏ i, if x i then w i else 1) using 2
      all_goals try with_reducible_and_instances rfl
      simp only [compatibleChoices, ownerOK, occ, markedPosition, iff_comm]
      split_ifs with h
      · exact ite_eq_left h
      · exact ite_eq_right h

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S] {k : ℕ}

private theorem map_label (f : R →+* S) (w : Projection R σ τ) (i : σ) :
    map f ((w i).elim X C) = (castProjection f w i).elim X C := by
  cases h : w i <;> simp [castProjection, h]

theorem map_projection_hom (f : R →+* S) (w : Projection R σ τ) (p : MvPolynomial σ R) :
    map f (w.hom p) = (castProjection f w).hom (map f p) := by
  have e : (map f).comp w.hom = (castProjection f w).hom.comp (map f) := by
    apply ringHom_ext
    · intro a
      simp [Projection.hom]
    · intro i
      simpa only [RingHom.comp_apply, Projection.hom, eval₂Hom_X', map_X] using map_label f w i
  exact DFunLike.congr_fun e p

theorem map_weightedCNF (f : R →+* S) (φ : CNF k) (w : Projection R (Fin k) τ) :
    map f (weightedCNF φ (fun i => (w i).elim X C)) =
      weightedCNF φ (fun i => (castProjection f w i).elim X C) := by
  classical
  simp only [weightedCNF, map_sum, apply_ite, map_zero, map_prod, map_one, map_label]

private theorem dyadic_projection (φ : CNF k) (w : Projection DyadicIntegers (Fin k) τ) :
    let m := literalCount φ
    let r := 3 * m + k * (m + 2) + φ.length
    ∃ ψ : Projection DyadicIntegers (Fin r × Fin r) τ,
      ψ.hom (permanentPolynomial DyadicIntegers r) = ExactOne.weightedExactOne φ
        (fun i => (w i).elim X C) := by
  let b : DyadicIntegers := -IsLocalization.Away.invSelf (2 : ℤ)
  have hb : -2 * b = 1 := by
    calc
      -2 * b = algebraMap ℤ DyadicIntegers 2 * IsLocalization.Away.invSelf (2 : ℤ) := by
        simp only [map_ofNat, b]
        ring
      _ = 1 := IsLocalization.Away.mul_invSelf _
  have hbc : -2 * C (σ := τ) b = 1 := by
    simpa only [map_neg, map_ofNat, map_mul, map_one] using congrArg (C (σ := τ)) hb
  obtain ⟨ψ, hψ⟩ := PermanentReduction.weightedLabelsProjection (ExactOne.occurrences φ) w b
  exact ⟨ψ, hψ.trans (PermanentReduction.permanent_graph_eq_weighted φ _ _ hbc)⟩

theorem integral_graph_projections {V : ℕ → Type*} {K : ℕ → ℕ}
    (φ : ∀ n, CNF (K n)) (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n)) :
    ∃ rH rP : ℕ → ℕ, PolynomiallyBounded rH ∧ PolynomiallyBounded rP ∧
      ∀ n, 2 ≤ rH n ∧ 2 ≤ rP n ∧
        (∃ ψ : Projection ℤ (Fin (rH n) × Fin (rH n)) (V n),
          ψ.hom (hamiltonianCyclePolynomial ℤ (rH n)) =
            weightedCNF (φ n) (fun i => (w n i).elim X C)) ∧
        ∃ ψ : Projection DyadicIntegers (Fin (rP n) × Fin (rP n)) (V n),
          ψ.hom (permanentPolynomial DyadicIntegers (rP n)) =
            map (Int.castRingHom DyadicIntegers) (weightedCNF (φ n) (fun i => (w n i).elim X C)) := by
  let ρ (n : ℕ) : CNF (K n) := normalizeClauses (φ n)
  let κ (n : ℕ) : ℕ := ExactOne.width (ρ n) + 1
  let δ (n : ℕ) : CNF (κ n) := ExactOne.pad (ExactOne.augment (ρ n))
  let m (n : ℕ) : ℕ := literalCount (δ n)
  let c (n : ℕ) : ℕ := (δ n).length
  have he {A : Type} [CommRing A] (n : ℕ) (v : Projection A (Fin (K n)) (V n)) :
      ExactOne.weightedExactOne (δ n) (fun i =>
        (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) v) i).elim X C) =
        weightedCNF (φ n) (fun i => (v i).elim X C) := by
    dsimp only [δ, κ]
    rw [ExactOne.weightedExactOne_padProjection]
    simp_rw [ExactOne.augmentProjection_eval, ExactOne.weightedExactOne_augment, ρ,
      weightedCNF_normalizeClauses]
  obtain ⟨hL, hlen⟩ := normalizeClauses_polynomial_bounds φ hl
  obtain ⟨hwidth, hocc⟩ := ExactOne.polynomial_bounds ρ hk hL
  have hκ : PolynomiallyBounded κ := hwidth.add (.const 1)
  have hm : PolynomiallyBounded m := by
    simpa only [m, δ, ExactOne.literalCount_pad] using hocc.add (.const 1)
  have hc : PolynomiallyBounded c := by
    have hrows := (hlen.add (hL.pow 2)).of_le (fun n => ExactOne.length_augment_le (ρ n))
    simpa only [c, δ, ExactOne.length_pad] using hrows.add (.const 1)
  refine ⟨fun n => κ n * (3 * m n + 4) + c n, fun n => 3 * m n + κ n * (m n + 2) + c n,
    (hκ.mul (((PolynomiallyBounded.const 3).mul hm).add (.const 4))).add hc,
    (((PolynomiallyBounded.const 3).mul hm).add (hκ.mul (hm.add (.const 2)))).add hc, ?_⟩
  intro n
  have hκ₀ : 0 < κ n := Nat.succ_pos _
  have hH : 2 ≤ κ n * (3 * m n + 4) := by
    exact (show 2 ≤ 1 * (3 * m n + 4) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  have hP : 2 ≤ κ n * (m n + 2) := by
    exact (show 2 ≤ 1 * (m n + 2) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := HCGadget.weighted_projection (δ n) hκ₀
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (w n)))
    refine ⟨ψ, ?_⟩
    rw [← he (A := ℤ) n (w n)]
    exact hψ
  · let f := Int.castRingHom DyadicIntegers
    obtain ⟨ψ, hψ⟩ := dyadic_projection (δ n)
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (castProjection f (w n))))
    refine ⟨ψ, ?_⟩
    rw [map_weightedCNF f, ← he (A := DyadicIntegers) n (castProjection f (w n))]
    exact hψ

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

universe u

theorem uniform_matrix_projections_of_weightedCNF {V : ℕ → Type*}
    (p : ∀ n, MvPolynomial (V n) ℤ) {K : ℕ → ℕ} (φ : ∀ n, CNF (K n))
    (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n))
    (he : ∀ n, weightedCNF (φ n) (fun i => (w n i).elim X C) = p n) :
    ∃ jHC jPer : ℕ → ℕ, PolynomiallyBounded jHC ∧ PolynomiallyBounded jPer ∧
      (∀ n, 2 ≤ jHC n ∧ 2 ≤ jPer n) ∧
      (∀ n (F : Type u) [Field F], ∃ ρ : Projection F (Fin (jHC n) × Fin (jHC n)) (V n),
        ρ.hom (hamiltonianCyclePolynomial F (jHC n)) = map (Int.castRingHom F) (p n)) ∧
      (∀ n (F : Type u) [Field F] (q : ℕ) [CharP F q], q ≠ 2 →
        ∃ ρ : Projection F (Fin (jPer n) × Fin (jPer n)) (V n),
          ρ.hom (permanentPolynomial F (jPer n)) = map (Int.castRingHom F) (p n)) := by
  obtain ⟨r, t, hr, ht, hg⟩ := integral_graph_projections φ w hk hl
  refine ⟨r, t, hr, ht, fun n => ⟨(hg n).1, (hg n).2.1⟩, ?_, ?_⟩
  · intro n F _
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.1
    let f := Int.castRingHom F
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_hamiltonianCyclePolynomial] using
        congrArg (map f) (hψ.trans (he n))⟩
  · intro n F _ q _ hq
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.2
    let f := dyadicToField F q hq
    have h : f.comp (Int.castRingHom DyadicIntegers) = Int.castRingHom F := Subsingleton.elim ..
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_permanentPolynomial, he, map_map, h] using
        congrArg (map f) hψ⟩

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

universe u

theorem uniform_matrix_projections_with_order :
    ∃ jHC jPer : ℕ → ℕ, PolynomiallyBounded jHC ∧ PolynomiallyBounded jPer ∧
      (∀ n, 2 ≤ jHC n ∧ 2 ≤ jPer n) ∧
      (∀ n (F : Type u) [Field F],
        ∃ ρ : Projection F (Fin (jHC n) × Fin (jHC n)) (Fin n × Bool),
          ρ.hom (hamiltonianCyclePolynomial F (jHC n)) = map (Int.castRingHom F) (Pstar n)) ∧
      (∀ n (F : Type u) [Field F] (q : ℕ) [CharP F q], q ≠ 2 →
        ∃ ρ : Projection F (Fin (jPer n) × Fin (jPer n)) (Fin n × Bool),
          ρ.hom (permanentPolynomial F (jPer n)) = map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨_, φ, w, hk, hl, he⟩ := signed_weightedCNF
  exact uniform_matrix_projections_of_weightedCNF Pstar φ w hk hl he

end BorderVNP
end Computability
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*}

theorem median_level (U : Finset V) (depth : V → ℕ) :
    ∃ m : ℕ, 2*(U.filter (fun v => depth v < m)).card ≤ U.card ∧
      2*(U.filter (fun v => m < depth v)).card ≤ U.card := by
  have hex : ∃ m : ℕ, U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := by
    refine ⟨U.sup depth,?_⟩
    have he : U.filter (fun v => depth v ≤ U.sup depth) = U :=
      Finset.filter_eq_self.mpr (fun v hv => Finset.le_sup hv)
    rw [he]; omega
  let m := Nat.find hex
  have hm : U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := Nat.find_spec hex
  refine ⟨m,?_,?_⟩
  · by_cases hz : m = 0
    · simp [hz]
    · have hmin := Nat.find_min hex (show m-1 < m by omega)
      have he : U.filter (fun v => depth v ≤ m-1) = U.filter (fun v => depth v < m) := by
        ext v
        simp only [Finset.mem_filter]
        have hmpos : 0 < m := Nat.pos_of_ne_zero hz
        rw [Nat.le_sub_one_iff_lt hmpos]
      rw [he] at hmin
      omega
  · have hh := U.card_filter_add_card_filter_not (fun v => depth v ≤ m)
    simp only [not_le] at hh
    omega

lemma sparse_level_in_interval (U : Finset V) (depth : V → ℤ) (l h : ℤ) (hlh : l ≤ h) :
    ∃ t ∈ Finset.Icc l h, (Finset.Icc l h).card * (U.filter (fun v => depth v = t)).card ≤ U.card := by
  classical
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image (Finset.Icc l h)
    (fun t => (U.filter (fun v => depth v = t)).card) ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,hlh⟩⟩
  refine ⟨t,ht,?_⟩
  calc
    _ = ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = t)).card := by simp
    _ ≤ ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = s)).card :=
      Finset.sum_le_sum (fun s hs => hmin s hs)
    _ = (U.filter (fun v => depth v ∈ Finset.Icc l h)).card :=
      Finset.sum_card_fiberwise_eq_card_filter U _ depth
    _ ≤ U.card := Finset.card_filter_le _ _

theorem two_sparse_levels (U : Finset V) (depth : V → ℤ) (m : ℤ) (a : ℕ) :
    ∃ L H : ℤ, L ≤ m ∧ m ≤ H ∧ H-L ≤ 2*a ∧
      (a+1)*(U.filter (fun v => depth v = L)).card ≤ U.card ∧
      (a+1)*(U.filter (fun v => depth v = H)).card ≤ U.card := by
  have ha : (0 : ℤ) ≤ a := by positivity
  obtain ⟨L,hL,hLc⟩ := sparse_level_in_interval U depth (m-a) m (by omega)
  obtain ⟨H,hH,hHc⟩ := sparse_level_in_interval U depth m (m+a) (by omega)
  have hcardL : (Finset.Icc (m-(a : ℤ)) m).card = a+1 := by rw [Int.card_Icc]; omega
  have hcardH : (Finset.Icc m (m+(a : ℤ))).card = a+1 := by rw [Int.card_Icc]; omega
  rw [hcardL] at hLc
  rw [hcardH] at hHc
  have hLd := Finset.mem_Icc.mp hL
  have hHd := Finset.mem_Icc.mp hH
  exact ⟨L,H,hLd.2,hHd.1,by omega,hLc,hHc⟩

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V C : Type*}

lemma preconnected_color_constant (G : SimpleGraph V) (U : Set V)
    (hc : (G.induce U).Preconnected) (color : V → C)
    (hcolor : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → color v = color w) :
    ∀ v ∈ U, ∀ w ∈ U, color v = color w := by
  have hp : ∀ {v w : U}, (G.induce U).Walk v w → color v.val = color w.val := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons v w u h p ih => exact (hcolor _ v.property _ w.property h).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := hc ⟨v,hv⟩ ⟨w,hw⟩
  exact hp p

theorem connected_avoids_level (G : SimpleGraph V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (U : Set V) (hc : (G.induce U).Preconnected) (z : ℤ)
    (hz : ∀ v ∈ U, depth v ≠ z) :
    ∀ v ∈ U, ∀ w ∈ U, (depth v < z ↔ depth w < z) := by
  have hh := preconnected_color_constant G U hc (fun v => depth v < z) (by
    intro v hv w hw hadj
    apply propext
    have hvz := hz v hv
    have hwz := hz w hw
    have hdist := hd v w hadj
    omega)
  intro v hv w hw
  exact Iff.of_eq (hh v hv w hw)

lemma graph_dist_int_adj (G : SimpleGraph V) (r : V) :
    ∀ v w, G.Adj v w → (G.dist r v : ℤ) ≤ (G.dist r w : ℤ)+1 ∧
      (G.dist r w : ℤ) ≤ (G.dist r v : ℤ)+1 := by
  intro v w h
  have hh := h.diff_dist_adj (u := r)
  omega

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

theorem annular_separator (G : SimpleGraph V) (U B : Finset V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (m L H : ℤ) (hLm : L ≤ m) (hmH : m ≤ H)
    (hbelow : 2*(U.filter (fun v => depth v < m)).card ≤ U.card)
    (habove : 2*(U.filter (fun v => m < depth v)).card ≤ U.card)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧
      S.card ≤ (U.filter (fun v => depth v = L)).card +
        (U.filter (fun v => depth v = H)).card +
        (B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)).card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  let A := U.filter (fun v => depth v = L)
  let C := U.filter (fun v => depth v = H)
  let I := B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)
  let S := (A ∪ C) ∪ (U ∩ I)
  have hSU : S ⊆ U := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_filter.mp hv).1
      · exact (Finset.mem_filter.mp hv).1
    · exact (Finset.mem_inter.mp hv).1
  refine ⟨S,hSU,?_,?_⟩
  · calc
      S.card ≤ (A ∪ C).card + (U ∩ I).card := Finset.card_union_le _ _
      _ ≤ A.card+C.card+I.card := Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_le_card Finset.inter_subset_right)
  · intro W hWU hWS hc
    have hWL : ∀ v ∈ (W : Set V), depth v ≠ L := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hWH : ∀ v ∈ (W : Set V), depth v ≠ H := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hcl := connected_avoids_level G depth hd (W : Set V) hc L hWL
    have hch := connected_avoids_level G depth hd (W : Set V) hc H hWH
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      by_cases hvl : depth v < L
      · have hsub : W ⊆ U.filter (fun w => depth w < m) := by
          intro w hw
          have hwl := (hcl v hv w hw).mp hvl
          exact Finset.mem_filter.mpr ⟨hWU hw,lt_of_lt_of_le hwl hLm⟩
        exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hbelow
      · by_cases hvh : H < depth v
        · have hsub : W ⊆ U.filter (fun w => m < depth w) := by
            intro w hw
            have hwne := hWH w hw
            have hiff := hch v hv w hw
            exact Finset.mem_filter.mpr ⟨hWU hw,by omega⟩
          exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans habove
        · apply hB W hWU _ hc
          apply Finset.disjoint_left.mpr
          intro w hw hwB
          have hwL := hWL w hw
          have hwH := hWH w hw
          have hvL := hWL v hv
          have hvH := hWH v hv
          have hliff := hcl v hv w hw
          have hhiff := hch v hv w hw
          have hband : L ≤ depth w ∧ depth w ≤ H := by omega
          apply Finset.disjoint_left.mp hWS hw
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hWU hw,
            Finset.mem_filter.mpr ⟨hwB,hband⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

theorem sqrt_separator_of_banded_hull (G : SimpleGraph V) (U B : Finset V)
    (depth : V → ℕ) (k : ℕ)
    (hd : ∀ v w, G.Adj v w → (depth v : ℤ) ≤ (depth w : ℤ)+1 ∧
      (depth w : ℤ) ≤ (depth v : ℤ)+1)
    (hband : ∀ L H : ℤ, (B.filter (fun v => L ≤ (depth v : ℤ) ∧ (depth v : ℤ) ≤ H)).card ≤
      k*(H-L+1).toNat)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  by_cases hU : U = ∅
  · subst U
    refine ⟨∅,Finset.Subset.refl _,by simp,?_⟩
    intro W hW _ _
    have : W = ∅ := Finset.subset_empty.mp hW
    simp [this]
  let a := Nat.sqrt U.card
  obtain ⟨m,hml,hmh⟩ := median_level U depth
  obtain ⟨L,H,hLm,hmH,hwidth,hLc,hHc⟩ := two_sparse_levels U (fun v => (depth v : ℤ)) m a
  have hml' : 2*(U.filter (fun v => (depth v : ℤ) < (m : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hml
  have hmh' : 2*(U.filter (fun v => (m : ℤ) < (depth v : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hmh
  obtain ⟨S,hSU,hSc,hsep⟩ := annular_separator G U B (fun v => (depth v : ℤ)) hd m L H hLm hmH hml' hmh' hB
  refine ⟨S,hSU,?_,hsep⟩
  have hroot : U.card < (a+1)*(a+1) := Nat.lt_succ_sqrt U.card
  have hLsmall : (U.filter (fun v => (depth v : ℤ) = L)).card ≤ a := by nlinarith
  have hHsmall : (U.filter (fun v => (depth v : ℤ) = H)).card ≤ a := by nlinarith
  have ha : 1 ≤ a := Nat.sqrt_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU))
  have hwidth' : (H-L+1).toNat ≤ 2*a+1 := by omega
  have hh := (hband L H).trans (Nat.mul_le_mul_left k hwidth')
  nlinarith

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*}

lemma exists_distance_parent (G : SimpleGraph V) (hG : G.Connected)
    (root v : V) (hv : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist root w + 1 = G.dist root v := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hv rfl).elim
  | @cons v w root h p =>
    refine ⟨w,h,?_⟩
    have hh := dist_le p
    have hd := h.diff_dist_adj (u := root)
    rw [G.dist_comm (u := w) (v := root)] at hh
    rw [G.dist_comm (u := v) (v := root)] at hp
    simp only [Walk.length_cons] at hp
    omega

variable [Fintype V]

theorem exists_bfs_tree (G : SimpleGraph V) (hG : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist root v = G.dist root v := by
  classical
  have : Nonempty V := ⟨root⟩
  let parent : V → V := fun v => if h : v = root then root else
    (exists_distance_parent G hG root v h).choose
  have hp : ∀ v, v ≠ root → G.Adj v (parent v) ∧
      G.dist root (parent v)+1 = G.dist root v := by
    intro v hv
    dsimp only [parent]
    rw [dite_eq_right hv]
    exact (exists_distance_parent G hG root v hv).choose_spec
  let T : SimpleGraph V := {
    Adj := fun v w => (v ≠ root ∧ parent v = w) ∨ (w ≠ root ∧ parent w = v)
    symm := ⟨by intro v w h; exact h.elim Or.inr Or.inl⟩
    loopless := ⟨by
      intro v h
      rcases h with ⟨hv,he⟩ | ⟨hv,he⟩ <;>
        exact (hp v hv).1.ne he.symm⟩ }
  have hle : T ≤ G := by
    intro v w h
    rcases h with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
    · exact (hp v hv).1
    · exact (hp w hw).1.symm
  have hpaths : ∀ v, ∃ p : T.Walk v root, p.length = G.dist root v := by
    intro v
    generalize hn : G.dist root v = n
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = root
      · subst v
        exact ⟨.nil,by simpa only [Walk.length_nil,SimpleGraph.dist_self] using hn⟩
      · have hd := (hp v hv).2
        obtain ⟨p,hp'⟩ := ih (G.dist root (parent v)) (by omega) (parent v) rfl
        exact ⟨p.cons (Or.inl ⟨hv,rfl⟩),by simp only [Walk.length_cons,hp']; omega⟩
  have hconn : T.Connected := by
    apply Connected.mk
    intro v w
    exact (show T.Reachable v root from ⟨(hpaths v).choose⟩).trans
      (show T.Reachable w root from ⟨(hpaths w).choose⟩).symm
  have hcard : Nat.card T.edgeSet + 1 ≤ Nat.card V := by
    let E := (Finset.univ.erase root).image (fun v => s(v,parent v))
    have hsub : T.edgeFinset ⊆ E := by
      intro e he
      induction e using Sym2.inductionOn with
      | hf v w =>
        have hadj : T.Adj v w := by simpa using he
        rcases hadj with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
        · exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩,Sym2.eq_swap⟩
    have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := Finset.univ.erase root)
      (f := fun v => s(v,parent v)))
    have he : (Finset.univ.erase root).card + 1 = Fintype.card V := by
      have hh : 0 < Fintype.card V := Fintype.card_pos
      simp only [Finset.card_erase_of_mem (Finset.mem_univ root),Finset.card_univ]
      omega
    rw [edgeFinset_card] at hh
    simp only [Nat.card_eq_fintype_card]
    omega
  have hT : T.IsTree := by
    apply isTree_iff_connected_and_card.mpr
    exact ⟨hconn,Nat.le_antisymm hcard hconn.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨T,hle,hT,?_⟩
  intro v
  apply le_antisymm
  · obtain ⟨p,hp'⟩ := hpaths v
    simpa only [T.dist_comm (u := v) (v := root),hp'] using dist_le p
  · exact (hconn root v).dist_anti hle

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {A B : Type*} [Fintype A]

lemma pushMass_nonneg (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a) :
    ∀ b, 0 ≤ pushMass f weight b := by
  classical
  intro b
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hw a
  · exact le_rfl

lemma pushMass_total [Fintype B] (f : A → B) (weight : A → ℝ) :
    ∑ b : B, pushMass f weight b = ∑ a : A, weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

lemma pushMass_sum (f : A → B) (weight : A → ℝ) (C : Finset B) :
    ∑ b ∈ C, pushMass f weight b =
      ∑ a ∈ Finset.univ.filter (fun a => f a ∈ C), weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

theorem mass_le_pushMass (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (U : Finset A) (C : Finset B) (hUC : ∀ a ∈ U, f a ∈ C) :
    ∑ a ∈ U, weight a ≤ ∑ b ∈ C, pushMass f weight b := by
  classical
  rw [pushMass_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUC a ha⟩
  · exact fun a _ _ => hw a

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [DecidableEq W]

lemma preconnected_image (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H)
    (U : Finset V) (hc : (G.induce (U : Set V)).Preconnected) :
    (H.induce (U.image f : Set W)).Preconnected := by
  let g : G.induce (U : Set V) →g H.induce (U.image f : Set W) := {
    toFun := fun v => ⟨f v,Finset.mem_image.mpr ⟨v,v.property,rfl⟩⟩
    map_rel' := fun h => f.map_adj h }
  apply hc.map g
  intro w
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp w.property
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

theorem component_separator_pullback (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G →g H) (hinj : Function.Injective f) (c : ℕ)
    (hH : ∀ U : Finset W, ∃ S : Finset W, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset W, A ⊆ U → Disjoint A S →
        (H.induce (A : Set W)).Preconnected → 2*A.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset V, A ⊆ U → Disjoint A S →
        (G.induce (A : Set V)).Preconnected → 2*A.card ≤ U.card := by
  classical
  obtain ⟨S,hSU,hSc,hsep⟩ := hH (U.image f)
  let S' := U.filter (fun v => f v ∈ S)
  have he : S'.image f = S := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hSU hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hw⟩,rfl⟩
  have hcS : S'.card = S.card := (Finset.card_image_of_injective S' hinj).symm.trans (congrArg Finset.card he)
  have hcU := Finset.card_image_of_injective U hinj
  refine ⟨S',Finset.filter_subset _ _,?_,?_⟩
  · rw [hcS]
    simpa only [hcU] using hSc
  · intro A hAU hAS hconn
    have hh := hsep (A.image f) (Finset.image_mono f hAU) (by
      apply Finset.disjoint_left.mpr
      intro w hw hwS
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.disjoint_left.mp hAS hv (Finset.mem_filter.mpr ⟨hAU hv,hwS⟩))
      (preconnected_image G H f A hconn)
    simpa only [Finset.card_image_of_injective _ hinj] using hh

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

theorem euler_le : M.euler ≤ 2 * (Nat.card (Quotient M.components) : ℤ) := by
  classical
  obtain ⟨l,hl,hcard,hpairs⟩ := involution_pairs M.edge M.edge_sq
  have hsupp : M.edge.support = Finset.univ := by
    ext x
    simp [mem_support,M.edge_ne]
  rw [hsupp,Finset.card_univ] at hcard
  have hprod : swaps l = M.edge := hl
  have hc : joins (SameCycle.setoid M.vertex) l = M.components := by
    apply le_antisymm
    · apply joins_le _ _ _ M.vertex_le_components
      intro ab hab
      apply M.edge_le_components
      rw [← (hpairs ab hab).2]
      exact SameCycle.rfl.apply_right
    · apply sup_le
      · exact le_joins _ _
      · have h1 : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
          intro a b hab
          exact (hab.eq_of_left rfl).sameCycle M.vertex
        have h := sameCycle_joins h1 l
        simpa only [one_mul,hprod] using h
  have h := potential_list (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l
  rw [hc,hprod] at h
  have he : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [he,← cycles_eq_card_classes M.vertex] at h
  have hn : (Fintype.card D : ℤ) = 2 * (l.length : ℤ) := by exact_mod_cast hcard.symm
  have heuler : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler,hn]
    omega
  rw [heuler]
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
variable (M : PictureMap D)

lemma graphPairing_graph (T : SimpleGraph M.GraphVertex) (hle : T ≤ M.underlyingGraph) :
    M.subpairingGraph (M.graphPairing T) (M.subpairing_sq _ (M.graphPairing_sub T)) = T := by
  ext v w
  constructor
  · rintro ⟨hne,x,rfl,rfl⟩
    rw [M.graphPairing_apply] at hne ⊢
    split_ifs at hne ⊢ with h
    · exact h
    · exact (hne rfl).elim
  · intro h
    obtain ⟨hne,x,hx,hy⟩ := hle h
    refine ⟨hne,x,hx,?_⟩
    rw [M.graphPairing_apply,ite_eq_left (by rwa [hx,hy])]
    exact hy

lemma subpairing_span_of_connected (q : Perm D) (hq : q*q = 1)
    (hc : (M.subpairingGraph q hq).Connected) :
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ := by
  let s := SameCycle.setoid M.vertex ⊔ SameCycle.setoid q
  let f : M.GraphVertex → Quotient s := Quotient.map id (show SameCycle.setoid M.vertex ≤ s from le_sup_left)
  have hadj : ∀ {v w}, (M.subpairingGraph q hq).Adj v w → f v = f w := by
    rintro v w ⟨_,x,rfl,rfl⟩
    exact Quotient.sound ((show SameCycle.setoid q ≤ s from le_sup_right) (SameCycle.rfl.apply_right (f := q)))
  have hpath : ∀ {v w}, (M.subpairingGraph q hq).Walk v w → f v = f w := by
    intro v w p
    induction p with
    | nil => rfl
    | cons h p ih => exact (hadj h).trans ih
  apply top_unique
  intro x y _
  obtain ⟨p⟩ := hc (M.vertexClass x) (M.vertexClass y)
  exact Quotient.exact (hpath p)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}

variable [Fintype D]

variable [DecidableEq D]

namespace PictureMap
variable (M : PictureMap D)

omit [Fintype D] in
lemma swap_subpair (a b : D) (he : M.edge a = b) (x : D) :
    swap a b x = x ∨ swap a b x = M.edge x := by
  by_cases ha : x = a
  · subst x; exact Or.inr (by rw [swap_apply_left,he])
  by_cases hb : x = b
  · subst x; apply Or.inr
    rw [swap_apply_right,← he,M.edge_edge]
  · exact Or.inl (swap_apply_of_ne_of_ne ha hb)

omit [Fintype D] in
lemma swaps_subpairing (l : List (D × D)) (hl : ∀ ab ∈ l, M.edge ab.1 = ab.2) (x : D) :
    swaps l x = x ∨ swaps l x = M.edge x := by
  induction l generalizing x with
  | nil => exact Or.inl rfl
  | cons ab l ih =>
    apply M.subpairing_mul (swap ab.1 ab.2) (swaps l)
    · exact M.swap_subpair _ _ (hl _ (by simp))
    · exact ih (fun cd hc => hl cd (List.mem_cons_of_mem _ hc))

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
namespace PictureMap
variable {D : Type*} (P : PictureMap D)

variable [Fintype D]

lemma dual_components : P.dual.components = P.components := by
  apply le_antisymm
  · apply P.dual.components_le
    · intro x
      exact P.vertex_le_components (SameCycle.rfl.apply_right)
    · intro x
      exact P.edge_le_components (SameCycle.rfl.apply_right)
  · apply P.components_le
    · intro x
      apply P.dual.vertex_le_components
      rw [P.dual_vertex]
      exact SameCycle.rfl.apply_right
    · intro x
      exact P.dual.edge_le_components (SameCycle.rfl.apply_right)

variable [DecidableEq D]

lemma dual_genusZero (h : P.GenusZero) : P.dual.GenusZero := by
  change P.dual.euler = 2 * (Nat.card (Quotient P.dual.components) : ℤ)
  rw [P.dual_euler,P.dual_components]
  exact h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma subpairing_components_le (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x) :
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤ M.components := by
  apply sup_le M.vertex_le_components
  apply sameCycle_le_of_apply
  intro x
  rcases hq x with hx | hx
  · rw [hx]
  · rw [hx]; exact M.edge_le_components SameCycle.rfl.apply_right

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D : Type*}

theorem card_quotient_split [Finite D] (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Nat.card (Quotient s) =
      Nat.card (Quotient (s.comap (Subtype.val : Subtype P → D))) +
      Nat.card (Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D))) := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have hc := Nat.card_congr (Equiv.Set.sumCompl {q : Quotient s | qP q})
  rw [Nat.card_sum] at hc
  rw [← Nat.card_congr e₁,← Nat.card_congr e₂]
  exact hc.symm

theorem comap_sup_of_invariant (r s : Setoid D) (P : D → Prop)
    (hr : ∀ {x y}, r x y → (P x ↔ P y))
    (hs : ∀ {x y}, s x y → (P x ↔ P y)) :
    (r ⊔ s).comap (Subtype.val : Subtype P → D) =
      r.comap Subtype.val ⊔ s.comap Subtype.val := by
  classical
  let t : Setoid (Subtype P) := r.comap Subtype.val ⊔ s.comap Subtype.val
  let f : D → Option (Quotient t) := fun x => if h : P x then some (Quotient.mk t ⟨x,h⟩) else none
  have hf : ∀ (u : Setoid D), (∀ {x y}, u x y → (P x ↔ P y)) →
      u.comap (Subtype.val : Subtype P → D) ≤ t → u ≤ Setoid.ker f := by
    intro u hu ht x y hxy
    change f x = f y
    by_cases hx : P x
    · have hy := (hu hxy).mp hx
      simp only [f,dite_eq_left hx,dite_eq_left hy]
      exact congrArg some (Quotient.sound (ht hxy))
    · have hy : ¬ P y := fun hy => hx ((hu hxy).mpr hy)
      simp only [f,dite_eq_right hx,dite_eq_right hy]
  have hjoin : r ⊔ s ≤ Setoid.ker f := sup_le (hf r hr le_sup_left) (hf s hs le_sup_right)
  apply le_antisymm
  · intro x y hxy
    have he := hjoin hxy
    change f x.val = f y.val at he
    simp only [f,dite_eq_left x.property,dite_eq_left y.property,Option.some.injEq] at he
    exact Quotient.exact he
  · apply sup_le
    · intro x y hxy; exact (le_sup_left : r ≤ r ⊔ s) hxy
    · intro x y hxy; exact (le_sup_right : s ≤ r ⊔ s) hxy

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] in
lemma invariant_of_sameCycle {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) {a b : D} (hab : p.SameCycle a b) : P a ↔ P b := by
  have hh : SameCycle.setoid p ≤ Setoid.ker P :=
    sameCycle_le_of_apply (fun x => propext (hp x).symm)
  exact Iff.of_eq (hh hab)

lemma cycles_subtype_split {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) :
    cycles p = cycles (p.subtypePerm hp) +
      cycles (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hp x))) := by
  have hc := card_quotient_split (SameCycle.setoid p) P (invariant_of_sameCycle p hp)
  have he (Q : D → Prop) (hQ : ∀ x, Q (p x) ↔ Q x) :
      Nat.card (Quotient ((SameCycle.setoid p).comap (Subtype.val : Subtype Q → D))) =
        Nat.card (Quotient (SameCycle.setoid (p.subtypePerm hQ))) := by
    exact Nat.card_congr (Quotient.congrRight (fun a b => (sameCycle_subtypePerm_iff p hQ a b).symm))
  rw [he P hp,he (fun x => ¬ P x) (fun x => not_congr (hp x))] at hc
  simp only [cycles_eq_card_classes]
  exact_mod_cast hc

end HyperbolicObstruction.PictureSwitch
end
end
end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma perm_transition_not_unique {C : Type*} (p : Perm D) (color : D → C) (x : D)
    (hx : color (p x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ p.SameCycle x y ∧ color (p y) ≠ color y := by
  classical
  by_contra h
  push Not at h
  let V := {y : D // p.SameCycle x y}
  let z : V := ⟨x,SameCycle.rfl⟩
  let r : Perm V := p.subtypePerm (fun y => sameCycle_apply_right)
  let f : V → ℕ := fun y => if color y.val = color x then 1 else 0
  have hz : f z = 1 := by simp [f,z]
  have hrz : f (r z) = 0 := by
    change (if color (p x) = color x then 1 else 0) = 0
    simp only [ite_eq_right hx]
  have hrest : ∀ y ∈ (Finset.univ : Finset V).erase z, f (r y) = f y := by
    intro y hy
    have hne : y.val ≠ x := fun he => (Finset.mem_erase.mp hy).1 (Subtype.ext he)
    have hc := h y.val hne y.property
    change (if color (p y.val) = color x then 1 else 0) =
      (if color y.val = color x then 1 else 0)
    rw [hc]
  have hs := Equiv.sum_comp r f
  have hs₁ := Finset.sum_erase_add (Finset.univ : Finset V) (f ∘ r) (Finset.mem_univ z)
  have hs₂ := Finset.sum_erase_add (Finset.univ : Finset V) f (Finset.mem_univ z)
  have he : ∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y =
      ∑ y ∈ (Finset.univ : Finset V).erase z, f y := by
    apply Finset.sum_congr rfl
    exact hrest
  change (∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y) + f (r z) = _ at hs₁
  rw [he,hrz] at hs₁
  rw [hz] at hs₂
  change (∑ y : V, f (r y)) = ∑ y : V, f y at hs
  simp only [Function.comp_apply] at hs₁
  omega

namespace PictureMap
variable (M : PictureMap D)

theorem boundary_dart_not_unique {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (x : D)
    (hx : color (M.edge x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ M.vertexClass y = M.vertexClass x ∧
      color (M.edge y) ≠ color y := by
  have hv : ∀ y, color (M.vertex y) = color (M.edge y) := by
    intro y
    exact hface (M.edge y)
  obtain ⟨y,hne,hcycle,hy⟩ := perm_transition_not_unique M.vertex color x (by rwa [hv])
  refine ⟨y,hne,(M.vertexClass_eq_iff y x).mpr hcycle.symm,?_⟩
  rwa [hv] at hy

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X : Type*} [Fintype X] (P : PictureMap X)
variable (selected raw : X → Prop) (hraw : ∀ x, raw (P.edge x) ↔ raw x)

lemma number_ne (x : X) : P.number x ≠ P.number (P.edge x) := by
  intro h
  exact P.edge_ne x ((Fintype.equivFin X).injective h).symm

lemma contactSide_injective : Function.Injective (P.contactSide selected raw hraw) := by
  intro x y he
  have hv := congrArg Subtype.val he
  rcases x with x | x <;> rcases y with y | y <;> dsimp only [contactSide] at hv
  · exact congrArg Sum.inl (Subtype.ext hv)
  · change x.val = P.edge y.val at hv
    have h1 := x.property.2.2.2
    rw [hv,P.edge_edge] at h1
    exact False.elim (not_lt_of_ge (le_of_lt y.property.2.2.2) h1)
  · change P.edge x.val = y.val at hv
    have h1 := y.property.2.2.2
    rw [← hv,P.edge_edge] at h1
    exact False.elim (not_lt_of_ge (le_of_lt x.property.2.2.2) h1)
  · exact congrArg Sum.inr (Subtype.ext (P.edge.injective hv))

lemma contactSide_surjective : Function.Surjective (P.contactSide selected raw hraw) := by
  intro y
  by_cases hh : P.number y.val < P.number (P.edge y.val)
  · exact ⟨.inl ⟨y.val,y.property.1,y.property.2.1,y.property.2.2,hh⟩,rfl⟩
  · have hg : P.number (P.edge y.val) < P.number y.val :=
      lt_of_le_of_ne (le_of_not_gt hh) (P.number_ne y.val).symm
    refine ⟨.inr ⟨P.edge y.val,(hraw y.val).mpr y.property.1,y.property.2.2,?_,?_⟩,?_⟩
    · rw [P.edge_edge]; exact y.property.2.1
    · rw [P.edge_edge]; exact hg
    · apply Subtype.ext; exact P.edge_edge y.val

include hraw in
lemma internal_card : Fintype.card (P.InternalSide selected raw) =
    2 * Fintype.card (P.Contact selected raw) := by
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨P.contactSide_injective selected raw hraw,P.contactSide_surjective selected raw hraw⟩)
  simpa only [Fintype.card_sum,two_mul] using h.symm

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

include hq in
omit [DecidableEq D] [Fintype D] [Nonempty D] in
lemma retained_raw_edge (x : D) : q (M.edge x) ≠ M.edge x ↔ q x ≠ x := by
  rw [M.subpairing_edge q hq]
  exact not_congr M.edge.injective.eq_iff

include hq in
omit [Nonempty D] in
lemma retained_contact_card : q.support.card = 2 * Fintype.card (M.RetainedContact q) := by
  have hh := M.internal_card (fun _ => True) (fun x => q x ≠ x)
    (M.retained_raw_edge q hq)
  have he : q.support.card = Fintype.card {x : D // q x ≠ x} := by
    simpa only [mem_support] using (Fintype.card_coe q.support).symm
  rw [he]
  simpa only [← Nat.card_eq_fintype_card,InternalSide,and_true] using hh

include hq in
omit [DecidableEq D] [Nonempty D] in
lemma retained_contact_covers (x : D) (hx : q x ≠ x) :
    ∃ a : M.RetainedContact q, a.val = x ∨ a.val = M.edge x := by
  by_cases hn : M.number x < M.number (M.edge x)
  · exact ⟨⟨x,hx,trivial,trivial,hn⟩,Or.inl rfl⟩
  · refine ⟨⟨M.edge x,(M.retained_raw_edge q hq x).mpr hx,trivial,trivial,?_⟩,Or.inr rfl⟩
    rw [M.edge_edge]
    exact lt_of_le_of_ne (le_of_not_gt hn) (M.number_ne x).symm

omit [Nonempty D] in
lemma subpairing_edges_subset_retained :
    (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset ⊆
      Finset.univ.image (M.retainedContactEdge q) := by
  intro e he
  induction e using Sym2.inductionOn with
  | hf v w =>
    have hadj : (M.subpairingGraph q (M.subpairing_sq q hq)).Adj v w := by simpa using he
    obtain ⟨hne,x,rfl,rfl⟩ := hadj
    have hx : q x ≠ x := fun hh => hne (congrArg M.vertexClass hh.symm)
    have hxe : q x = M.edge x := (hq x).resolve_left hx
    obtain ⟨a,ha | ha⟩ := M.retained_contact_covers q hq x hx
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by simp [retainedContactEdge,ha,hxe]⟩
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by
        simp only [retainedContactEdge,ha,M.edge_edge,hxe]
        exact Sym2.eq_swap⟩

theorem tree_retained_contacts_bijective (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) :
    Function.Injective (M.retainedContactEdge q) ∧
    (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset =
      Finset.univ.image (M.retainedContactEdge q) := by
  classical
  have heuler := M.subpairing_euler q hq hG
  rw [hspan,card_quotient_top_one,hboundary,cycles_eq_card_classes] at heuler
  change (Nat.card M.GraphVertex : ℤ) + 1 - (q.support.card : ℤ)/2 = 2 at heuler
  have hc := M.retained_contact_card q hq
  have hcZ : (q.support.card : ℤ) = 2*(Fintype.card (M.RetainedContact q) : ℤ) := by
    exact_mod_cast hc
  rw [hcZ] at heuler
  have hv : Fintype.card M.GraphVertex = Fintype.card (M.RetainedContact q) + 1 := by
    rw [Nat.card_eq_fintype_card] at heuler
    omega
  have hconn := M.subpairing_connected q (M.subpairing_sq q hq) hspan
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at hlo
  have hs := M.subpairing_edges_subset_retained q hq
  have hle := Finset.card_le_card hs
  have hi := Finset.card_image_le (s := Finset.univ) (f := M.retainedContactEdge q)
  rw [Finset.card_univ] at hi
  have heq : (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset = Finset.univ.image (M.retainedContactEdge q) := by
    apply Finset.eq_of_subset_of_card_le hs
    omega
  refine ⟨?_,heq⟩
  have hic : (Finset.univ.image (M.retainedContactEdge q)).card =
      (Finset.univ : Finset (M.RetainedContact q)).card := by
    rw [Finset.card_univ]
    rw [← heq]
    omega
  have hinj := Finset.card_image_iff.mp hic
  exact fun a b hab => hinj (Finset.mem_univ a) (Finset.mem_univ b) hab

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)
variable (hG : M.GenusZero) (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
variable (hboundary : cycles (M.vertex*q) = 1)

omit [DecidableEq D] [Nonempty D] in
lemma retained_contact_edge_of_covers (x : D) (a : M.RetainedContact q)
    (ha : a.val = x ∨ a.val = M.edge x) :
    M.retainedContactEdge q a = s(M.vertexClass x,M.vertexClass (M.edge x)) := by
  rcases ha with ha | ha
  · simp only [retainedContactEdge,ha]
  · simp only [retainedContactEdge,ha,M.edge_edge]
    exact Sym2.eq_swap

include hq hG hspan hboundary in
lemma tree_retained_loopless (x : D) (hx : q x ≠ x) :
    M.vertexClass x ≠ M.vertexClass (M.edge x) := by
  obtain ⟨a,ha⟩ := M.retained_contact_covers q hq x hx
  have he := (M.tree_retained_contacts_bijective q hq hG hspan hboundary).2
  have hm : s(M.vertexClass x,M.vertexClass (M.edge x)) ∈
      (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset := by
    rw [he]
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,M.retained_contact_edge_of_covers q x a ha⟩
  have hadj : (M.subpairingGraph q (M.subpairing_sq q hq)).Adj
      (M.vertexClass x) (M.vertexClass (M.edge x)) := by simpa using hm
  exact hadj.1

include hq hG hspan hboundary in

theorem tree_retained_dart_unique (x y : D) (hx : q x ≠ x) (hy : q y ≠ y)
    (hv : M.vertexClass x = M.vertexClass y)
    (hw : M.vertexClass (M.edge x) = M.vertexClass (M.edge y)) : x = y := by
  obtain ⟨a,ha⟩ := M.retained_contact_covers q hq x hx
  obtain ⟨b,hb⟩ := M.retained_contact_covers q hq y hy
  have hab : a = b := (M.tree_retained_contacts_bijective q hq hG hspan hboundary).1 (by
    rw [M.retained_contact_edge_of_covers q x a ha,
      M.retained_contact_edge_of_covers q y b hb,hv,hw])
  have habv := congrArg Subtype.val hab
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ha.symm.trans (habv.trans hb)
  · have he : x = M.edge y := ha.symm.trans (habv.trans hb)
    exact False.elim (M.tree_retained_loopless q hq hG hspan hboundary y hy
      (hv.symm.trans (congrArg M.vertexClass he)))
  · have he : M.edge x = y := ha.symm.trans (habv.trans hb)
    exact False.elim (M.tree_retained_loopless q hq hG hspan hboundary x hx
      (hv.trans (congrArg M.vertexClass he).symm))
  · exact M.edge.injective (ha.symm.trans (habv.trans hb))

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
variable {V : Type*} [Fintype V]

theorem weighted_tree_centroid (G : SimpleGraph V) (hG : G.IsTree) (weight : V → ℝ) :
    ∃ v : V, ∀ w : V, G.Adj v w →
      2 * ∑ x ∈ treeBranch G v w, weight x ≤ ∑ x : V, weight x := by
  let potential : V → ℝ := fun v => ∑ x : V, weight x * G.dist x v
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ potential Finset.univ_nonempty
  refine ⟨v,?_⟩
  intro w hadj
  have hid : potential w + 2 * ∑ x ∈ treeBranch G v w, weight x =
      potential v + ∑ x : V, weight x := by
    unfold potential treeBranch
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases hG.dist_eq_dist_add_one_of_adj x hadj with h | h
    · have hx : G.dist x w < G.dist x v := by omega
      rw [ite_eq_left hx,h,Nat.cast_add,Nat.cast_one]
      ring
    · have hx : ¬G.dist x w < G.dist x v := by omega
      rw [ite_eq_right hx,h,Nat.cast_add,Nat.cast_one]
      ring
  have hle := hmin w (Finset.mem_univ w)
  linarith

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset SimpleGraph
variable {V : Type*}

lemma tree_path_length_eq_dist {G : SimpleGraph V} (hG : G.IsTree) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist x y
  have heq := hG.isAcyclic.subsingleton_path x y |>.elim ⟨p,hp⟩ ⟨q,hq⟩
  have hwalk : p = q := congrArg Subtype.val heq
  rwa [hwalk]

variable [Fintype V] [DecidableEq V]

lemma treeBranch_of_avoiding_walk {G : SimpleGraph V} (hG : G.IsTree) {v w x : V}
    (hadj : G.Adj v w) (p : G.Walk x w) (havoid : v ∉ p.support) :
    x ∈ treeBranch G v w := by
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hv : v ∉ q.support := fun h => havoid (p.support_bypass_subset_support h)
  obtain ⟨r,hr,hrl⟩ := hG.connected.exists_path_of_dist x v
  have hw : w ∈ r.support :=
    hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hr hq hadj hv
  have hid := hG.isAcyclic.path_concat hq hr hadj.symm hw
  have hql := tree_path_length_eq_dist hG q hq
  rw [hid,Walk.length_concat,hql] at hrl
  simp only [treeBranch,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem weighted_tree_vertex_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ S : Finset V, v ∉ S → (G.induce (S : Set V)).Preconnected →
      2 * ∑ x ∈ S, weight x ≤ ∑ x : V, weight x := by
  obtain ⟨v,hv⟩ := weighted_tree_centroid G hG weight
  refine ⟨v,?_⟩
  intro S hvS hconn
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist v x
    cases p with
    | nil => exact (hvS hx).elim
    | @cons v w x hadj q =>
      have havoid : v ∉ q.support := by
        have hnodup := hp.support_nodup
        exact (List.nodup_cons.mp (by simpa only [Walk.support_cons] using hnodup)).1
      have hsub : S ⊆ treeBranch G v w := by
        intro y hy
        obtain ⟨r⟩ := hconn ⟨y,hy⟩ ⟨x,hx⟩
        let r' := r.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
        have hr' : v ∉ r'.support := by
          intro h
          rw [Walk.support_map] at h
          obtain ⟨z,_,hz⟩ := List.mem_map.mp h
          exact hvS (hz ▸ z.property)
        apply treeBranch_of_avoiding_walk hG hadj (r'.append q.reverse)
        intro h
        have hh := (Walk.mem_support_append_iff r' q.reverse).mp h
        rcases hh with hh | hh
        · exact hr' hh
        · exact havoid (by simpa using hh)
      exact le_trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)) (by norm_num)) (hv w hadj)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun x _ => hw x)

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma tree_closer_neighbor_mem_path {G : SimpleGraph V} (hG : G.IsTree)
    {r v w : V} (p : G.Walk r v) (hp : p.IsPath) (hadj : G.Adj v w)
    (hd : G.dist r w < G.dist r v) : w ∈ p.support := by
  by_contra hw
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist r w
  have hv := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hadj.symm hw
  have heq := hG.isAcyclic.path_concat hp hq hadj hv
  have hpl := tree_path_length_eq_dist hG p hp
  rw [heq,Walk.length_concat,hpl] at hql
  omega

lemma tree_closer_neighbor_unique {G : SimpleGraph V} (hG : G.IsTree)
    {r v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hda : G.dist r a < G.dist r v) (hdb : G.dist r b < G.dist r v) : a = b := by
  obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist r v
  exact (hG.isAcyclic.eq_penultimate_of_adj_end hp ha
    (tree_closer_neighbor_mem_path hG p hp ha hda)).trans
      (hG.isAcyclic.eq_penultimate_of_adj_end hp hb
        (tree_closer_neighbor_mem_path hG p hp hb hdb)).symm

variable [Fintype V]

theorem tree_boundary_in_hull {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) (S : Set V) (hS : RootClosed G root S) (B : V → Prop)
    (hB : ∀ v, B v → v ∉ S → ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ B a ∧ B b) :
    ∀ v, B v → v ∈ S := by
  classical
  by_contra h
  push Not at h
  obtain ⟨v,hv,hvS⟩ := h
  let U := Finset.univ.filter (fun x => B x ∧ x ∉ S)
  have hU : U.Nonempty := ⟨v,by simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨hv,hvS⟩⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U (G.dist root) hU
  have hxB : B x ∧ x ∉ S := by simpa only [U,Finset.mem_filter,Finset.mem_univ,true_and] using hx
  obtain ⟨a,b,hab,ha,hb,haB,hbB⟩ := hB x hxB.1 hxB.2
  have hdown : ∀ y, G.Adj x y → B y → G.dist root y < G.dist root x := by
    intro y hxy hyB
    rcases hG.dist_eq_dist_add_one_of_adj root hxy with hd | hd
    · omega
    · have hyS : y ∉ S := by
        intro hy
        exact hxB.2 (hS y hy x hxy.symm (by omega))
      have hyU : y ∈ U := by
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨hyB,hyS⟩
      have hm := hmax y hyU
      omega
  exact hab (tree_closer_neighbor_unique hG ha hb (hdown a ha haB) (hdown b hb hbB))

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

theorem face_color_boundary_in_hull (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (root : M.GraphVertex) (S : Set M.GraphVertex)
    (hS : RootClosed (M.subpairingGraph q (M.subpairing_sq q hq)) root S)
    {C : Type*} (color : D → C) (hface : ∀ x, color (M.face x) = color x)
    (hother : ∀ x, q x = x → color (M.edge x) ≠ color x → M.vertexClass x ∈ S) :
    ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S := by
  let G := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : G.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let B : M.GraphVertex → Prop := fun v => ∃ x, M.vertexClass x = v ∧ color (M.edge x) ≠ color x
  have hb : ∀ v, B v → v ∈ S := by
    apply tree_boundary_in_hull hT root S hS B
    intro v hv hvS
    obtain ⟨x,hxv,hxc⟩ := hv
    have hxq : q x ≠ x := fun he => hvS (hxv ▸ hother x he hxc)
    obtain ⟨y,hyx,hyv,hyc⟩ := M.boundary_dart_not_unique color hface x hxc
    have hyq : q y ≠ y := fun he => hvS ((hyv.trans hxv) ▸ hother y he hyc)
    have hxe : q x = M.edge x := (hq x).resolve_left hxq
    have hye : q y = M.edge y := (hq y).resolve_left hyq
    refine ⟨M.vertexClass (M.edge x),M.vertexClass (M.edge y),?_,?_,?_,?_,?_⟩
    · intro he
      exact hyx (M.tree_retained_dart_unique q hq hG hspan hboundary x y hxq hyq hyv.symm he).symm
    · refine ⟨?_,x,hxv,?_⟩
      · rw [← hxv]
        exact M.tree_retained_loopless q hq hG hspan hboundary x hxq
      · rw [hxe]
    · refine ⟨?_,y,hyv.trans hxv,?_⟩
      · rw [← hxv,← hyv]
        exact M.tree_retained_loopless q hq hG hspan hboundary y hyq
      · rw [hye]
    · refine ⟨M.edge x,rfl,?_⟩
      rw [M.edge_edge]
      exact hxc.symm
    · refine ⟨M.edge y,rfl,?_⟩
      rw [M.edge_edge]
      exact hyc.symm
  intro x hx
  exact hb _ ⟨x,rfl,hx⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*}

lemma rootedTreePath_isPath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    (rootedTreePath G hG r a).IsPath :=
  (hG.connected.exists_path_of_dist r a).choose_spec.1

variable [DecidableEq V]

lemma mem_treePathHull {G : SimpleGraph V} {hG : G.IsTree} {r v : V} {A : Finset V} :
    v ∈ treePathHull G hG r A ↔ ∃ a ∈ A, v ∈ (rootedTreePath G hG r a).support := by
  simp only [treePathHull,Finset.mem_biUnion,List.mem_toFinset]

lemma subset_treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    A ⊆ treePathHull G hG r A := by
  intro a ha
  exact mem_treePathHull.mpr ⟨a,ha,(rootedTreePath G hG r a).end_mem_support⟩

lemma treePathHull_rootClosed (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    RootClosed G r (treePathHull G hG r A : Set V) := by
  intro v hv w hvw hd
  obtain ⟨a,ha,hva⟩ := mem_treePathHull.mp hv
  let p := rootedTreePath G hG r a
  have hp : p.IsPath := rootedTreePath_isPath G hG r a
  have hw : w ∈ (p.takeUntil v hva).support :=
    tree_closer_neighbor_mem_path hG (p.takeUntil v hva) (hp.takeUntil hva) hvw hd
  exact mem_treePathHull.mpr ⟨a,ha,p.support_takeUntil_subset_support hva hw⟩

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

omit [DecidableEq D] [Fintype D] in
lemma vertexClass_vertex (x : D) : M.vertexClass (M.vertex x) = M.vertexClass x :=
  (M.vertexClass_eq_iff _ _).mpr SameCycle.rfl.apply_left

omit [DecidableEq D] [Fintype D] in
lemma dual_vertexClass_face (x : D) : M.dual.vertexClass (M.face x) = M.dual.vertexClass x := by
  apply (M.dual.vertexClass_eq_iff _ _).mpr
  rw [M.dual_vertex]
  exact SameCycle.rfl.apply_left

omit [DecidableEq D] in
lemma corner_mem (f : M.dual.GraphVertex) (x : D) (hx : M.dual.vertexClass x = f) :
    M.vertexClass x ∈ M.faceCorners f :=
  Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

omit [DecidableEq D] in
lemma corner_opposite_mem (f : M.dual.GraphVertex) (x : D)
    (hx : M.dual.vertexClass (M.edge x) = f) : M.vertexClass x ∈ M.faceCorners f := by
  have hh := M.corner_mem f (M.face (M.edge x)) ((M.dual_vertexClass_face _).trans hx)
  change M.vertexClass (M.vertex x) ∈ M.faceCorners f at hh
  rwa [M.vertexClass_vertex] at hh

variable (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

omit [DecidableEq D] [Fintype D] in
lemma cotreeColor_face (f : M.dual.GraphVertex) (x : D) :
    M.cotreeColor q hq f (M.face x) = M.cotreeColor q hq f x := by
  unfold cotreeColor
  rw [M.dual_vertexClass_face]

omit [DecidableEq D] [Fintype D] in
lemma cotreeColor_fixed_edge (f : M.dual.GraphVertex) (x : D)
    (hx : q x = x) (hf : M.dual.vertexClass x ≠ f)
    (he : M.dual.vertexClass (M.edge x) ≠ f) :
    M.cotreeColor q hq f (M.edge x) = M.cotreeColor q hq f x := by
  by_cases hc : M.dual.vertexClass x = M.dual.vertexClass (M.edge x)
  · exact congrArg (((M.cotreeGraph q hq).deleteIncidenceSet f).connectedComponentMk) hc.symm
  · apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    apply SimpleGraph.deleteIncidenceSet_adj.mpr
    refine ⟨?_,he,hf⟩
    apply SimpleGraph.Adj.symm
    refine ⟨hc,x,rfl,?_⟩
    rw [mul_apply,M.subpairing_edge q hq,hx]

variable [Nonempty D]

theorem cotree_color_boundary_in_path_hull (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) (root : M.GraphVertex)
    (f : M.dual.GraphVertex) :
    ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ treePathHull (M.subpairingGraph q (M.subpairing_sq q hq))
        (M.subpairing_isTree hG q hq hspan hboundary) root (M.faceCorners f) := by
  apply M.face_color_boundary_in_hull q hq hG hspan hboundary root _
    (treePathHull_rootClosed _ _ root _) (M.cotreeColor q hq f) (M.cotreeColor_face q hq f)
  intro x hx hc
  by_cases hf : M.dual.vertexClass x = f
  · exact subset_treePathHull _ _ _ _ (M.corner_mem f x hf)
  · by_cases he : M.dual.vertexClass (M.edge x) = f
    · exact subset_treePathHull _ _ _ _ (M.corner_opposite_mem f x he)
    · exact (hc (M.cotreeColor_fixed_edge q hq f x hx hf he)).elim

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

include hq in
omit [DecidableEq D] [Fintype D] [Nonempty D] in
lemma complement_boundary_eq : M.face * (q*M.edge) = M.vertex*q := by
  have hcomm : q*M.edge = M.edge*q := by
    ext x; exact M.subpairing_edge q hq x
  have hface : M.face = M.vertex*M.edge := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hface]
  calc
    _ = M.vertex * (M.edge*q) * M.edge := by simp only [mul_assoc]
    _ = M.vertex * (q*M.edge) * M.edge := by rw [← hcomm]
    _ = (M.vertex*q) * (M.edge*M.edge) := by simp only [mul_assoc]
    _ = M.vertex*q := by rw [M.edge_sq,mul_one]

theorem cotree_isTree (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) : (M.cotreeGraph q hq).IsTree := by
  have hconn : M.components = ⊤ := top_unique (hspan ▸ M.subpairing_components_le q hq)
  let r := q*M.edge
  have hr := M.complement_subpairing q hq
  have hrb : cycles (M.face*r) = 1 := by
    rw [show M.face*r = M.vertex*q from M.complement_boundary_eq q hq,hboundary]
  have hqE := M.subpairing_euler q hq hG
  rw [hspan,card_quotient_top_one,hboundary] at hqE
  have hrE := M.dual.subpairing_euler r hr (M.dual_genusZero hG)
  rw [M.dual_vertex,hrb] at hrE
  have hE := hG
  change cycles M.vertex + cycles M.face - (Fintype.card D : ℤ)/2 =
    2*(Nat.card (Quotient M.components) : ℤ) at hE
  rw [hconn,card_quotient_top_one] at hE
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hq,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hh
    omega
  obtain ⟨l,_,hl,_⟩ := involution_pairs q (M.subpairing_sq q hq)
  obtain ⟨t,_,ht,_⟩ := involution_pairs r (M.subpairing_sq r hr)
  have hc : Nat.card (Quotient (SameCycle.setoid M.face ⊔ SameCycle.setoid r)) = 1 := by omega
  have hds : SameCycle.setoid M.face ⊔ SameCycle.setoid r = ⊤ :=
    setoid_eq_of_card_eq le_top (hc.trans card_quotient_top_one.symm)
  apply M.dual.subpairing_isTree (M.dual_genusZero hG) r hr
  · simpa only [M.dual_vertex] using hds
  · simpa only [M.dual_vertex] using hrb

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

omit [DecidableEq D]

lemma color_eq_on_vertex_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (x y : D) (hv : M.vertexClass x = M.vertexClass y) (hx : M.vertexClass x ∉ S) :
    color x = color y := by
  classical
  let f : D → Option C := fun z => if M.vertexClass z ∈ S then none else some (color z)
  have hf : ∀ z, f (M.vertex z) = f z := by
    intro z
    simp only [f,M.vertexClass_vertex]
    by_cases hz : M.vertexClass z ∈ S
    · rw [ite_eq_left hz,ite_eq_left hz]
    · rw [ite_eq_right hz,ite_eq_right hz]
      congr 1
      have he : color (M.edge z) = color z := by
        by_contra hh
        exact hz (hboundary z hh)
      exact (hface (M.edge z)).trans he
  have he : f x = f y := (sameCycle_le_of_apply (s := Setoid.ker f)
    (fun z => (hf z).symm)) ((M.vertexClass_eq_iff _ _).mp hv)
  have hy : M.vertexClass y ∉ S := hv ▸ hx
  simp only [f,ite_eq_right hx,ite_eq_right hy,Option.some.injEq] at he
  exact he

lemma vertexColor_eq_dart_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (x : D) (hx : M.vertexClass x ∉ S) :
    M.vertexColor color (M.vertexClass x) = color x := by
  apply M.color_eq_on_vertex_outside color hface S hboundary
  · exact M.vertexClass_representative _
  · rwa [M.vertexClass_representative]

lemma vertexColor_adj_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    {v w : M.GraphVertex} (hadj : M.underlyingGraph.Adj v w) (hv : v ∉ S) (hw : w ∉ S) :
    M.vertexColor color v = M.vertexColor color w := by
  obtain ⟨hne,x,rfl,rfl⟩ := hadj
  rw [M.vertexColor_eq_dart_outside color hface S hboundary _ hv,
    M.vertexColor_eq_dart_outside color hface S hboundary _ hw]
  by_contra he
  exact hv (hboundary x (fun hh => he hh.symm))

theorem vertexColor_connected_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (U : Set M.GraphVertex) (hU : ∀ v ∈ U, v ∉ S)
    (hconn : (M.underlyingGraph.induce U).Preconnected) :
    ∀ v ∈ U, ∀ w ∈ U, M.vertexColor color v = M.vertexColor color w := by
  have hpath : ∀ {a b : U}, (M.underlyingGraph.induce U).Walk a b →
      M.vertexColor color a.val = M.vertexColor color b.val := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a b c h p ih =>
      exact (M.vertexColor_adj_outside color hface S hboundary h
        (hU a.val a.property) (hU b.val b.property)).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := hconn ⟨v,hv⟩ ⟨w,hw⟩
  exact hpath p

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]
variable (M : PictureMap D)

lemma faceCorners_card_le_fiber (f : M.dual.GraphVertex) :
    (M.faceCorners f).card ≤ Nat.card {x : D // M.dual.vertexClass x = f} := by
  have hh := Finset.card_image_le (f := M.vertexClass)
    (s := Finset.univ.filter (fun x => M.dual.vertexClass x = f))
  change (M.faceCorners f).card ≤ _ at hh
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact hh

theorem faceCorners_card_le (k : ℕ)
    (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (f : M.dual.GraphVertex) : (M.faceCorners f).card ≤ k := by
  have hh := M.faceCorners_card_le_fiber f
  let x := M.dual.vertexRepresentative f
  have hx : M.dual.vertexClass x = f := M.dual.vertexClass_representative f
  have he : Nat.card {y : D // M.dual.vertexClass y = f} =
      Nat.card {y : D // M.face.SameCycle x y} := by
    rw [← hx,Nat.card_congr (M.dual.vertex_fiber_equiv x),M.dual_vertex]
  rw [he,Nat.card_eq_fintype_card] at hh
  exact hh.trans (hdegree x)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
open SimpleGraph
variable {V : Type*}

lemma deleteIncidence_reachable_center_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).Reachable v w ↔ v = w := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons h p => exact ((deleteIncidenceSet_adj.mp h).2.1 rfl).elim
  · rintro rfl; exact .rfl

lemma deleteIncidence_center_component_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).connectedComponentMk w =
      (G.deleteIncidenceSet v).connectedComponentMk v ↔ w = v := by
  constructor
  · intro h
    exact ((deleteIncidence_reachable_center_iff G v w).mp
      (ConnectedComponent.exact h.symm)).symm
  · rintro rfl; rfl

variable [Fintype V] [DecidableEq V]

theorem weighted_tree_component_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ C : (G.deleteIncidenceSet v).ConnectedComponent,
      C ≠ (G.deleteIncidenceSet v).connectedComponentMk v →
      2 * ∑ x ∈ C.supp.toFinset, weight x ≤ ∑ x : V, weight x := by
  classical
  obtain ⟨v,hv⟩ := weighted_tree_vertex_separator G hG weight hw
  refine ⟨v,?_⟩
  intro C hC
  have hnot : v ∉ C.supp := fun h => hC h.symm
  apply hv C.supp.toFinset
  · simpa only [Set.mem_toFinset] using hnot
  · have hc := C.connected_toSimpleGraph.preconnected
    change ((G.deleteIncidenceSet v).induce C.supp).Preconnected at hc
    rw [G.induce_deleteIncidenceSet_of_notMem hnot] at hc
    have he : (C.supp.toFinset : Set V) = C.supp := Set.coe_toFinset C.supp
    rw [he]
    exact hc

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

theorem lift_spanning_tree (T : SimpleGraph M.GraphVertex)
    (hle : T ≤ M.underlyingGraph) (hT : T.IsTree) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      M.subpairingGraph q (M.subpairing_sq q hq) = T := by
  let p := M.graphPairing T
  have hp := M.graphPairing_sub T
  have hpg := M.graphPairing_graph T hle
  have hspan := M.subpairing_span_of_connected p (M.subpairing_sq p hp)
    (hpg ▸ hT.connected)
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs p (M.subpairing_sq p hp)
  let t := forestEdges (SameCycle.setoid M.vertex) l
  let q := swaps t
  have hmem : ∀ ab ∈ l, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases hp ab.1 with he | he
    · exact ((hpairs ab hab).1 (he.symm.trans (hpairs ab hab).2)).elim
    · exact he.symm.trans (hpairs ab hab).2
  have hq := M.swaps_subpairing t (fun ab hab => hmem ab ((forestEdges_sublist _ l).subset hab))
  have hjoin : joins (SameCycle.setoid M.vertex) l = ⊤ :=
    (joins_pairing M.vertex p l hl (fun ab hab => (hpairs ab hab).2)).trans hspan
  have hb : cycles (M.vertex*q) = 1 := by
    have hc := forestEdges_cycles M.vertex (SameCycle.setoid M.vertex) le_rfl l
    have hd := forestEdges_card (SameCycle.setoid M.vertex) l
    rw [hjoin,card_quotient_top_one,← cycles_eq_card_classes] at hd
    change cycles (M.vertex*q) = _ at hc
    omega
  have hqs : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ := by
    have hs : SameCycle.setoid (M.vertex*q) = ⊤ := by
      apply setoid_eq_of_card_eq le_top
      rw [cycles_eq_card_classes] at hb
      have hc : Nat.card (Quotient (SameCycle.setoid (M.vertex*q))) = 1 := by exact_mod_cast hb
      exact hc.trans card_quotient_top_one.symm
    exact top_unique (hs ▸ sameCycle_mul_le (p := M.vertex) (q := q) le_sup_left le_sup_right)
  let Q := M.subpairingGraph q (M.subpairing_sq q hq)
  have hQT : Q ≤ T := by
    rintro v w ⟨hne,x,rfl,rfl⟩
    have hx : q x ≠ x := fun he => hne (congrArg M.vertexClass he.symm)
    have hqx : q x = M.edge x := (hq x).resolve_left hx
    rw [hqx]
    have hex : ∃ ab ∈ t, x = ab.1 ∨ x = ab.2 := by
      by_contra hh
      push Not at hh
      exact hx (swaps_fix_of_outside t x hh)
    obtain ⟨ab,hab,ha | ha⟩ := hex
    all_goals
      have habl := (forestEdges_sublist _ l).subset hab
      have hpab := (hpairs ab habl).2
      have ht : T.Adj (M.vertexClass ab.1) (M.vertexClass ab.2) := by
        rw [show p ab.1 = if T.Adj (M.vertexClass ab.1) (M.vertexClass (M.edge ab.1))
          then M.edge ab.1 else ab.1 from rfl] at hpab
        split_ifs at hpab with hadj
        · rwa [hpab] at hadj
        · exact ((hpairs ab habl).1 hpab).elim
    · simpa only [ha,hmem ab habl] using ht
    · have haedge : M.edge ab.2 = ab.1 := by rw [← hmem ab habl,M.edge_edge]
      simpa only [ha,haedge] using ht.symm
  have hQc : Q.Connected := M.subpairing_connected q (M.subpairing_sq q hq) hqs
  have hmin := SimpleGraph.isTree_iff_minimal_connected.mp hT
  have hEQ : Q = T := le_antisymm hQT (hmin.2 hQc hQT)
  exact ⟨q,hq,hqs,hb,hEQ⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

theorem bfs_subpairing (hc : M.underlyingGraph.Connected) (root : M.GraphVertex) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      ∀ v, (M.subpairingGraph q (M.subpairing_sq q hq)).dist root v =
        M.underlyingGraph.dist root v := by
  obtain ⟨T,hle,hT,hdepth⟩ := exists_bfs_tree M.underlyingGraph hc root
  obtain ⟨q,hq,hspan,hb,he⟩ := M.lift_spanning_tree T hle hT
  exact ⟨q,hq,hspan,hb,fun v => by rw [he]; exact hdepth v⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

theorem root_path_weighted_separator (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (root : M.GraphVertex)
    (weight : M.GraphVertex → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    ∃ f : M.dual.GraphVertex, ∀ U : Finset M.GraphVertex,
      Disjoint U (treePathHull _ (M.subpairing_isTree hG q hq hspan hboundary) root (M.faceCorners f)) →
      (M.underlyingGraph.induce (U : Set M.GraphVertex)).Preconnected →
      2 * ∑ v ∈ U, weight v ≤ ∑ v : M.GraphVertex, weight v := by
  classical
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let A : M.GraphVertex → M.dual.GraphVertex :=
    fun v => M.dual.vertexClass (M.vertexRepresentative v)
  let mass := pushMass A weight
  have hm : ∀ f, 0 ≤ mass f := pushMass_nonneg A weight hw
  obtain ⟨f,hf⟩ := weighted_tree_component_separator (M.cotreeGraph q hq)
    (M.cotree_isTree q hq hG hspan hboundary) mass hm
  let S := treePathHull T hT root (M.faceCorners f)
  refine ⟨f,?_⟩
  intro U hUS hconn
  have hout : ∀ v ∈ U, v ∉ (S : Set M.GraphVertex) := by
    intro v hv hs
    exact Finset.disjoint_left.mp hUS hv hs
  have hbound : ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ (S : Set M.GraphVertex) :=
    M.cotree_color_boundary_in_path_hull q hq hG hspan hboundary root f
  have hcolor := M.vertexColor_connected_outside (M.cotreeColor q hq f)
    (M.cotreeColor_face q hq f) (S : Set M.GraphVertex) hbound
    (U : Set M.GraphVertex) hout hconn
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv⟩ := hU
    let H := (M.cotreeGraph q hq).deleteIncidenceSet f
    let C := H.connectedComponentMk (A v)
    have hAf : A v ≠ f := by
      intro he
      have hcorner := M.corner_mem f (M.vertexRepresentative v) he
      rw [M.vertexClass_representative] at hcorner
      exact hout v hv (subset_treePathHull T hT root (M.faceCorners f) hcorner)
    have hC : C ≠ H.connectedComponentMk f := by
      intro he
      exact hAf ((deleteIncidence_center_component_iff (M.cotreeGraph q hq) f (A v)).mp he)
    have hUC : ∀ w ∈ U, A w ∈ C.supp.toFinset := by
      intro w hwU
      rw [Set.mem_toFinset]
      exact hcolor w hwU v hv
    calc
      2 * ∑ v ∈ U, weight v ≤ 2 * ∑ g ∈ C.supp.toFinset, mass g :=
        mul_le_mul_of_nonneg_left (mass_le_pushMass A weight hw U C.supp.toFinset hUC) (by norm_num)
      _ ≤ ∑ g : M.dual.GraphVertex, mass g := hf C hC
      _ = ∑ v : M.GraphVertex, weight v := pushMass_total A weight
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun v _ => hw v)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma rootedTreePath_depth_injOn (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    Set.InjOn (fun v => G.dist r v) ((rootedTreePath G hG r a).support.toFinset : Set V) := by
  intro v hv w hw he
  have hv' := List.mem_toFinset.mp hv
  have hw' := List.mem_toFinset.mp hw
  have hvget := (rootedTreePath G hG r a).getVert_length_takeUntil hv'
  have hwget := (rootedTreePath G hG r a).getVert_length_takeUntil hw'
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hv')] at hvget
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hw')] at hwget
  exact hvget.symm.trans ((congrArg (rootedTreePath G hG r a).getVert he).trans hwget)

lemma tree_path_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree) (r a : V) (L H : ℤ) :
    ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ (H-L+1).toNat := by
  classical
  calc
    _ ≤ (Finset.Icc L H).card := by
      apply Finset.card_le_card_of_injOn (fun v => (G.dist r v : ℤ))
      · intro v hv
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hv).2
      · intro v hv w hw he
        apply rootedTreePath_depth_injOn G hG r a
          (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
        change (G.dist r v : ℤ) = (G.dist r w : ℤ) at he
        exact_mod_cast he
    _ = (H-L+1).toNat := by rw [Int.card_Icc]; congr 1; omega

theorem treePathHull_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (A : Finset V) (L H : ℤ) :
    ((treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ A.card*(H-L+1).toNat := by
  classical
  have he : (treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H) =
      A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset.filter
        (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)) := by
    ext v
    simp only [Finset.mem_filter,mem_treePathHull,Finset.mem_biUnion,List.mem_toFinset]
    aesop
  rw [he]
  calc
    _ ≤ ∑ a ∈ A, ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (H-L+1).toNat :=
      Finset.sum_le_sum (fun a _ => tree_path_intBand_card_le G hG r a L H)
    _ = A.card*(H-L+1).toNat := by simp

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

theorem sqrt_component_separator (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (k : ℕ) (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card := by
  classical
  let root : M.GraphVertex := M.vertexClass (Classical.choice inferInstance)
  obtain ⟨q,hq,hspan,hb,hd⟩ := M.bfs_subpairing hc root
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hb
  let weight : M.GraphVertex → ℝ := fun v => if v ∈ U then 1 else 0
  have hw : ∀ v, 0 ≤ weight v := by intro v; dsimp [weight]; split_ifs <;> norm_num
  obtain ⟨f,hf⟩ := M.root_path_weighted_separator q hq hG hspan hb root weight hw
  let B := treePathHull T hT root (M.faceCorners f)
  apply sqrt_separator_of_banded_hull M.underlyingGraph U B (M.underlyingGraph.dist root) k
    (graph_dist_int_adj M.underlyingGraph root)
  · intro L H
    have he : ∀ v, M.underlyingGraph.dist root v = T.dist root v := fun v => (hd v).symm
    simp only [he]
    exact (treePathHull_intBand_card_le T hT root (M.faceCorners f) L H).trans
      (Nat.mul_le_mul_right _ (M.faceCorners_card_le k (fun dart => by
        simpa only [← Nat.card_eq_fintype_card] using hdegree dart) f))
  · intro W hWU hWB hconn
    have hh := hf W hWB hconn
    have htotal : ∑ v : M.GraphVertex, weight v = (U.card : ℝ) := by
      simp [weight]
    have hpart : ∑ v ∈ W, weight v = (W.card : ℝ) := by
      calc
        _ = ∑ v ∈ W, (1 : ℝ) := Finset.sum_congr rfl (fun vertex hvertex => ite_eq_left (hWU hvertex))
        _ = _ := by simp
    rw [htotal,hpart] at hh
    exact_mod_cast hh

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]

namespace PictureMap
variable (M : PictureMap D) (P : D → Prop)

lemma restrict_components (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).components = M.components.comap (Subtype.val : Subtype P → D) := by
  rw [components,restrict_vertex,components]
  have hv : ∀ x, P (M.vertex x) ↔ P x := fun x => (hf (M.edge x)).trans (he x)
  rw [comap_sup_of_invariant _ _ P (invariant_of_sameCycle M.vertex hv)
    (invariant_of_sameCycle M.edge he)]
  congr 1
  · ext x y
    exact sameCycle_subtypePerm_iff M.vertex hv x y
  · ext x y
    exact sameCycle_subtypePerm_iff M.edge he x y

lemma component_invariant (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x)
    {x y : D} (h : M.components x y) : P x ↔ P y := by
  have hh : M.components ≤ Setoid.ker P :=
    M.components_le (fun x => propext (hf x).symm) (fun x => propext (he x).symm)
  exact Iff.of_eq (hh h)

lemma components_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    Nat.card (Quotient M.components) =
      Nat.card (Quotient (M.restrict P hf he).components) +
      Nat.card (Quotient (M.restrict (fun x => ¬ P x)
        (fun x => not_congr (hf x)) (fun x => not_congr (he x))).components) := by
  rw [restrict_components,restrict_components]
  exact card_quotient_split M.components P (M.component_invariant P hf he)

variable [DecidableEq D]

lemma card_darts_even (M : PictureMap D) : ∃ n : ℤ, (Fintype.card D : ℤ) = 2*n := by
  obtain ⟨l,_,hc,_⟩ := involution_pairs M.edge M.edge_sq
  have hs : M.edge.support = Finset.univ := by ext x; simp [mem_support,M.edge_ne]
  rw [hs,Finset.card_univ] at hc
  exact ⟨l.length,by exact_mod_cast hc.symm⟩

theorem euler_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    M.euler = (M.restrict P hf he).euler + (M.restrict (fun x => ¬ P x)
      (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler := by
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at hc
  obtain ⟨n,hn⟩ := (M.restrict P hf he).card_darts_even
  obtain ⟨m,hm⟩ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).card_darts_even
  have hv := cycles_subtype_split M.vertex (fun x => (hf (M.edge x)).trans (he x))
  have hface := cycles_subtype_split M.face hf
  simp only [euler]
  rw [M.restrict_vertex P hf he,M.restrict_vertex (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))]
  dsimp only [restrict]
  have hc' : (Fintype.card D : ℤ) = Fintype.card (Subtype P) + Fintype.card {x : D // ¬ P x} := by
    exact_mod_cast hc.symm
  omega

theorem restrict_genusZero (hM : M.GenusZero)
    (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).GenusZero := by
  have hE := M.euler_split P hf he
  have hC := M.components_split P hf he
  have h₁ := (M.restrict P hf he).euler_le
  have h₂ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler_le
  change M.euler = _ at hM
  change (M.restrict P hf he).euler = _
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D)

lemma star_face_to_left (x : StarDart D) :
    M.triangulation.face.SameCycle x (.inl (starIndex x)) := by
  rcases x with x | (x | x)
  · exact SameCycle.rfl
  · exact (SameCycle.rfl (x := Sum.inl x)).apply_left
  · exact (SameCycle.rfl (x := Sum.inr (Sum.inr x))).apply_right

lemma triangulation_face_cycle (x y : StarDart D) :
    M.triangulation.face.SameCycle x y ↔ starIndex x = starIndex y := by
  constructor
  · intro h
    apply sameCycle_one.mp (semiconj_perm_sameCycle
      (t := (1 : Perm D)) (j := starIndex) ?_ h)
    rintro (z | (z | z)) <;> rfl
  · intro h
    exact (M.star_face_to_left x).trans (by rw [h]; exact (M.star_face_to_left y).symm)

variable [DecidableEq D] [Fintype D]

lemma triangulation_face_cycles : cycles M.triangulation.face = (Fintype.card D : ℤ) := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ starIndex M.triangulation_face_cycle ?_]
  · rw [Nat.card_eq_fintype_card]
  · intro x; exact ⟨.inl x,rfl⟩

lemma triangulation_face_degree (x : StarDart D) :
    Fintype.card {y : StarDart D // M.triangulation.face.SameCycle x y} = 3 := by
  rw [Fintype.card_of_subtype
    ({.inl (starIndex x),.inr (.inl (starIndex x)),.inr (.inr (starIndex x))} : Finset (StarDart D))
    (by
      rintro (y | (y | y)) <;> rw [M.triangulation_face_cycle] <;>
        simp [starIndex,eq_comm])]
  simp

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] [Fintype D] in
lemma starVertexClass_surjective : Function.Surjective M.starVertexClass := by
  intro z
  rcases z with z | z
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨.inl x,rfl⟩
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨.inr (.inr x),rfl⟩

lemma triangulation_vertex_cycles : cycles M.triangulation.vertex = cycles M.vertex + cycles M.face := by
  rw [cycles_eq_card_classes,
    card_quotient_of_classifier _ M.starVertexClass M.star_vertex_cycle M.starVertexClass_surjective,
    Nat.card_sum,Nat.cast_add,← cycles_eq_card_classes,← cycles_eq_card_classes]

omit [DecidableEq D] in
lemma star_components_lift : M.components ≤ Setoid.comap Sum.inl M.triangulation.components := by
  apply M.components_le
  · intro x
    apply M.triangulation.components.trans'
      (M.triangulation.face_le_components
        (show M.triangulation.face.SameCycle (.inl x) (.inr (.inl x)) from SameCycle.rfl.apply_right))
    exact M.triangulation.vertex_le_components
      (show M.triangulation.vertex.SameCycle (.inr (.inl x)) (.inl (M.face x)) from SameCycle.rfl.apply_right)
  · intro x
    exact M.triangulation.edge_le_components
      (show M.triangulation.edge.SameCycle (.inl x) (.inl (M.edge x)) from SameCycle.rfl.apply_right)

omit [DecidableEq D] in
lemma star_components (x y : StarDart D) :
    M.triangulation.components x y ↔ M.starComponent x = M.starComponent y := by
  have hle : M.triangulation.components ≤ Setoid.ker M.starComponent := by
    apply M.triangulation.components_le
    · rintro (z | (z | z)) <;> rfl
    · rintro (z | (z | z))
      · exact Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right)
      · exact Quotient.sound (M.face_le_components SameCycle.rfl.apply_right)
      · exact Quotient.sound (M.face_le_components SameCycle.rfl.symm_apply_right)
  refine ⟨fun h => hle h,?_⟩
  intro h
  exact M.triangulation.components.trans'
    (M.triangulation.face_le_components (M.star_face_to_left x))
    (M.triangulation.components.trans'
      (M.star_components_lift (Quotient.exact h))
      (M.triangulation.face_le_components (M.star_face_to_left y).symm))

omit [DecidableEq D] in
lemma triangulation_components_card : Nat.card (Quotient M.triangulation.components) =
    Nat.card (Quotient M.components) := by
  apply card_quotient_of_classifier _ M.starComponent M.star_components
  intro z
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  exact ⟨.inl x,rfl⟩

lemma triangulation_euler : M.triangulation.euler = M.euler := by
  obtain ⟨k,hk⟩ := M.card_darts_even
  rw [euler,euler,M.triangulation_vertex_cycles,M.triangulation_face_cycles]
  change cycles M.vertex + cycles M.face + (Fintype.card D : ℤ) -
    (Fintype.card (D ⊕ (D ⊕ D)) : ℤ) / 2 = _
  rw [Fintype.card_sum,Fintype.card_sum,Nat.cast_add,Nat.cast_add]
  omega

theorem triangulation_genusZero (h : M.GenusZero) : M.triangulation.GenusZero := by
  change M.triangulation.euler = 2*(Nat.card (Quotient M.triangulation.components) : ℤ)
  rw [M.triangulation_euler,M.triangulation_components_card]
  exact h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma triangulation_connected (hc : M.underlyingGraph.Connected) :
    M.triangulation.underlyingGraph.Connected := by
  have : Nonempty M.triangulation.GraphVertex := by
    obtain ⟨v⟩ := hc.nonempty
    exact ⟨M.starOldVertex v⟩
  apply SimpleGraph.Connected.mk
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      apply (M.triangulation.underlying_reachable_iff x y).mpr
      apply (M.star_components x y).mpr
      exact Quotient.sound ((M.underlying_reachable_iff _ _).mp (hc _ _))

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

theorem planar_component_separator (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card := by
  have hs := M.triangulation.sqrt_component_separator (M.triangulation_genusZero hG)
    (M.triangulation_connected hc) 3 (fun x => (M.triangulation_face_degree x).le)
  exact component_separator_pullback M.underlyingGraph M.triangulation.underlyingGraph
    M.starOldHom M.starOldVertex_injective 11 (by simpa using hs) U

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion SimpleGraph
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (C : M.underlyingGraph.ConnectedComponent)

lemma componentPicture_genusZero (hG : M.GenusZero) : (M.componentPicture C).GenusZero :=
  M.restrict_genusZero _ hG _ _

omit [DecidableEq D] in
lemma componentPicture_connected : (M.componentPicture C).underlyingGraph.Connected := by
  have : Nonempty (M.componentPicture C).GraphVertex :=
    ⟨(M.componentPicture C).vertexClass (Classical.choice (M.componentDarts_nonempty C))⟩
  apply Connected.mk
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      apply ((M.componentPicture C).underlying_reachable_iff x y).mpr
      change (M.restrict (M.componentDarts C) _ _).components x y
      rw [M.restrict_components]
      exact (M.underlying_reachable_iff x.val y.val).mp
        (C.reachable_of_mem_supp x.property y.property)

theorem graph_component_separator (hG : M.GenusZero) (U : Finset C.supp) :
    ∃ S : Finset C.supp, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset C.supp, W ⊆ U → Disjoint W S →
        (C.toSimpleGraph.induce (W : Set C.supp)).Preconnected → 2*W.card ≤ U.card := by
  exact component_separator_pullback C.toSimpleGraph (M.componentPicture C).underlyingGraph
    (M.componentHom C) (M.componentVertex_injective C) 11
    ((M.componentPicture C).planar_component_separator (M.componentPicture_genusZero C hG)
      (M.componentPicture_connected C)) U

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem component_separators_union (G : SimpleGraph V) (c : ℕ)
    (hcomp : ∀ C : G.ConnectedComponent, ∀ U : Finset C.supp,
      ∃ S : Finset C.supp, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
        ∀ W : Finset C.supp, W ⊆ U → Disjoint W S →
          (C.toSimpleGraph.induce (W : Set C.supp)).Preconnected → 2*W.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  have hcolor (W : Finset V) (hc : (G.induce (W : Set V)).Preconnected) :
      ∀ v ∈ W, ∀ w ∈ W, G.connectedComponentMk v = G.connectedComponentMk w :=
    preconnected_color_constant G (W : Set V) hc G.connectedComponentMk
      (fun _ _ _ _ hadj => ConnectedComponent.sound hadj.reachable)
  by_cases hbig : ∃ C : G.ConnectedComponent, U.card < 2*(U.filter (fun v => G.connectedComponentMk v = C)).card
  · obtain ⟨C,hbig⟩ := hbig
    let UC : Finset C.supp := Finset.univ.filter (fun v => v.val ∈ U)
    have hUCimage : UC.image Subtype.val = U.filter (fun v => G.connectedComponentMk v = C) := by
      ext v
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,UC]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨hw,w.property⟩
      · intro hv
        exact ⟨⟨v,hv.2⟩,hv.1,rfl⟩
    have hUCcard : UC.card = (U.filter (fun v => G.connectedComponentMk v = C)).card := by
      rw [← hUCimage,Finset.card_image_of_injective _ Subtype.val_injective]
    have hUCle : UC.card ≤ U.card := hUCcard.trans_le (Finset.card_filter_le _ _)
    obtain ⟨SC,hSCU,hSCcard,hSCsep⟩ := hcomp C UC
    let S := SC.image Subtype.val
    have hSU : S ⊆ U := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (hSCU hw)).2
    refine ⟨S,hSU,?_,?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hSCcard.trans (Nat.mul_le_mul_left c (Nat.sqrt_le_sqrt hUCle))
    · intro W hWU hWS hc
      by_cases hmeet : ∃ v ∈ W, G.connectedComponentMk v = C
      · obtain ⟨v,hv,hvC⟩ := hmeet
        have hall : ∀ w ∈ W, w ∈ C.supp := by
          intro w hw
          exact (hcolor W hc w hw v hv).trans hvC
        let WC : Finset C.supp := Finset.univ.filter (fun w => w.val ∈ W)
        have hWCimage : WC.image Subtype.val = W := by
          ext w
          simp only [Finset.mem_image,WC,Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨z,hz,rfl⟩; exact hz
          · intro hw; exact ⟨⟨w,hall w hw⟩,hw,rfl⟩
        have hWCcard : WC.card = W.card := by
          rw [← hWCimage,Finset.card_image_of_injective _ Subtype.val_injective]
        have hWCU : WC ⊆ UC := by
          intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hWU (Finset.mem_filter.mp hw).2⟩
        have hWCdisj : Disjoint WC SC := by
          apply Finset.disjoint_left.mpr
          intro w hw hwS
          exact Finset.disjoint_left.mp hWS (Finset.mem_filter.mp hw).2
            (Finset.mem_image.mpr ⟨w,hwS,rfl⟩)
        have hWCconn : (C.toSimpleGraph.induce (WC : Set C.supp)).Preconnected := by
          let g : G.induce (W : Set V) →g C.toSimpleGraph.induce (WC : Set C.supp) := {
            toFun := fun w => ⟨⟨w.val,hall w.val w.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩⟩
            map_rel' := fun h => h }
          apply hc.map g
          intro w
          exact ⟨⟨w.val.val,(Finset.mem_filter.mp w.property).2⟩,Subtype.ext (Subtype.ext rfl)⟩
        have hh := hSCsep WC hWCU hWCdisj hWCconn
        rw [hWCcard] at hh
        exact hh.trans hUCle
      · have hdisj : Disjoint W (U.filter (fun v => G.connectedComponentMk v = C)) := by
          apply Finset.disjoint_left.mpr
          intro v hv hvC
          exact hmeet ⟨v,hv,(Finset.mem_filter.mp hvC).2⟩
        have hsub : W ∪ U.filter (fun v => G.connectedComponentMk v = C) ⊆ U :=
          Finset.union_subset hWU (Finset.filter_subset _ _)
        have hh := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hh
        omega
  · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    intro W hWU _ hc
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      have hsub : W ⊆ U.filter (fun w => G.connectedComponentMk w = G.connectedComponentMk v) := by
        intro w hw
        exact Finset.mem_filter.mpr ⟨hWU hw,hcolor W hc w hw v hv⟩
      have hh := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      have hn := not_lt.mp (fun h => hbig ⟨G.connectedComponentMk v,h⟩)
      exact hh.trans hn
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe u

section
section

noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

theorem genusZero_component_separator (hG : M.GenusZero) (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card :=
  component_separators_union M.underlyingGraph 11 (fun C => M.graph_component_separator C hG) U

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic.RecursiveBlock

open MatrixMultiplication.Foundation

variable {F : Type*} [Field F]

namespace LinearExpression

variable {Input : Type*}

theorem cost_sumFin (n : ℕ) (f : Fin n → Expression F Input) :
    (sumFin n f).cost = (∑ i, (f i).cost) + n := by
  induction n with
  | zero => simp [sumFin, Expression.cost]
  | succ n ih =>
    simp only [sumFin, Expression.cost, ih, Fin.sum_univ_succ]
    omega

end LinearExpression

namespace Family

variable {Input Mid Output : Type*}

theorem cost_expressions [Fintype Output] (e : Output → Expression F Input) :
    (expressions e).cost = ∑ o, (e o).cost :=
  (Expression.compileFamily e).cost_eq

end Family

end MatrixMultiplication.Arithmetic.RecursiveBlock

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_positive_relation (A : I → E) (s : Finset I)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ g : I → ℝ, (∑ i ∈ s, g i • A i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ :=
    (not_linearIndepOn_finset_iff (R := ℝ) (v := A)).mp h
  rcases lt_or_gt_of_ne hgi with hneg | hpos
  · refine ⟨fun j ↦ -g j, ?_, i, hi, neg_pos.mpr hneg⟩
    simp_rw [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  · exact ⟨g, hg, i, hi, hpos⟩

private theorem exists_nonneg_representation_erase [DecidableEq I] (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ i ∈ s, ∃ v : I → ℝ, (∀ j ∈ s.erase i, 0 ≤ v j) ∧
      (∑ j ∈ s.erase i, v j • A j) = ∑ j ∈ s, w j • A j := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ := exists_positive_relation A s h
  let p := s.filter fun i ↦ 0 < g i
  obtain ⟨i₀, hi₀, hmin⟩ :
      ∃ i₀ ∈ p, ∀ j ∈ p, w i₀ / g i₀ ≤ w j / g j := by
    apply p.exists_min_image
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hgi₀ : 0 < g i₀ := (Finset.mem_filter.mp hi₀).2
  let v : I → ℝ := fun j ↦ w j - w i₀ / g i₀ * g j
  have hvi₀ : v i₀ = 0 := by simp [v, ne_of_gt hgi₀]
  refine ⟨i₀, hi₀s, v, ?_, ?_⟩
  · intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    dsimp [v]
    apply sub_nonneg.mpr
    by_cases hjp : j ∈ p
    · have hgj : 0 < g j := (Finset.mem_filter.mp hjp).2
      exact (le_div_iff₀ hgj).mp (hmin j hjp)
    · have hgj : g j ≤ 0 := by
        simpa only [p, Finset.mem_filter, hjs, true_and, not_lt] using hjp
      exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw i₀ hi₀s) hgi₀.le) hgj).trans (hw j hjs)
  · calc
      (∑ j ∈ s.erase i₀, v j • A j) = ∑ j ∈ s, v j • A j := by
        apply Finset.sum_erase
        rw [hvi₀, zero_smul]
      _ = ∑ j ∈ s, w j • A j := by
        simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, hg, smul_zero, sub_zero]

theorem exists_nonneg_representation_linearIndependent (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset I, t ⊆ s ∧ LinearIndependent ℝ (fun i : t ↦ A i) ∧
      ∃ v : I → ℝ, (∀ i ∈ t, 0 ≤ v i) ∧
        (∑ i ∈ t, v i • A i) = ∑ i ∈ s, w i • A i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : LinearIndependent ℝ (fun i : s ↦ A i)
    · exact ⟨s, Finset.Subset.refl _, hs, w, hw, rfl⟩
    · obtain ⟨i, hi, v, hv, heq⟩ := exists_nonneg_representation_erase A s w hw hs
      obtain ⟨t, hts, ht, z, hz, hzeq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) v hv
      exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, z, hz, hzeq.trans heq⟩

theorem exists_linearIndependent_subcone [Fintype I] (A : I → E) {x : E}
    (hx : x ∈ PointedCone.hull ℝ (Set.range A)) :
    ∃ s : Finset I, LinearIndependent ℝ (fun i : s ↦ A i) ∧
      x ∈ PointedCone.hull ℝ (Set.range (fun i : s ↦ A i)) := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).mp hx
  obtain ⟨s, _, hs, v, hv, heq⟩ :=
    exists_nonneg_representation_linearIndependent A Finset.univ
      (fun i ↦ (w i : ℝ)) (fun i _ ↦ (w i).property)
  refine ⟨s, hs, ?_⟩
  have hsum : (∑ i ∈ s, v i • A i) = x := by
    exact heq.trans (by simpa only [← Nonneg.coe_smul] using hw)
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact PointedCone.smul_mem _ (hv i hi)
    (PointedCone.subset_hull ⟨⟨i, hi⟩, rfl⟩)

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Topology

namespace MatrixMultiplication.AuxiliarySeparation

theorem mem_pointedCone_hull_range_iff {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℝ E] (A : I → E) (x : E) :
    x ∈ PointedCone.hull ℝ (Set.range A) ↔
      ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • A i = x := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : ℝ), fun i ↦ (c i).2, hc⟩
  · rintro ⟨c, hc, hcx⟩
    exact ⟨fun i ↦ ⟨c i, hc i⟩, hcx⟩

theorem isClosed_pointedCone_hull_range_of_linearIndependent
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) (hA : LinearIndependent ℝ A) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  let f := Fintype.linearCombination ℝ A
  have hf : IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA.fintypeLinearCombination_injective)
  have hnonneg : IsClosed {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const : Continuous fun _ : I → ℝ ↦ (0 : ℝ)) (continuous_apply i)
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      f '' {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    ext x
    change x ∈ PointedCone.hull ℝ (Set.range A) ↔ _
    rw [mem_pointedCone_hull_range_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact hf.isClosedMap _ hnonneg

theorem isClosed_pointedCone_hull_range
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  classical
  let S := {s : Finset I // LinearIndependent ℝ (fun i : s ↦ A i)}
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      ⋃ s : S, (PointedCone.hull ℝ (Set.range (fun i : s.1 ↦ A i)) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := exists_linearIndependent_subcone A hx
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      apply Submodule.span_mono _ hs
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun s : S ↦
    isClosed_pointedCone_hull_range_of_linearIndependent _ s.2

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_nat_eq_mul_rat_of_den_dvd {q : ℚ} (hq : 0 ≤ q)
    {D : ℕ} (hD : q.den ∣ D) :
    ∃ c : ℕ, (D : ℚ) * q = (c : ℚ) := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hnum]
  calc
    (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
    _ = k * (q.num : ℚ) := by rw [Rat.den_mul_eq_num]

theorem exists_nat_mul_eq_nat {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i, (D : ℚ) * q i = (c i : ℚ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hc : ∀ i, ∃ c : ℕ, (D : ℚ) * q i = (c : ℚ) := by
    intro i
    exact exists_nat_eq_mul_rat_of_den_dvd (hq i)
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
  choose c hc using hc
  exact ⟨D, hD, c, hc⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_ratLinear_one :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)

theorem exists_ratLinear_retraction :
    ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  obtain ⟨p, hp⟩ := exists_ratLinear_one
  refine ⟨p, fun q ↦ ?_⟩
  have h := p.map_smul q (1 : ℝ)
  simpa [hp] using h

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_rat_convex_weights_of_affineIndependent
    {I J : Type*} [Fintype I] (v : I → J → ℚ) (b : J → ℚ)
    (w : I → ℝ)
    (hpos : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (heq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast b)
    (hind : AffineIndependent ℝ (fun i ↦ rationalVectorCast (v i))) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∑ i, q i • v i = b := by
  classical
  obtain ⟨p, hp⟩ := exists_ratLinear_retraction
  have hpone : p 1 = 1 := by simpa using hp 1
  let q : I → ℚ := fun i ↦ p (w i)
  have hqsum : ∑ i, q i = 1 := by
    simpa only [q, map_sum, hpone] using congrArg p hsum
  have hqeq : ∑ i, q i • v i = b := by
    funext j
    have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] at hj
    have hj' := congrArg p hj
    simp only [map_sum, hp] at hj'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert hj' using 1
    all_goals try with_reducible_and_instances rfl
    apply Finset.sum_congr rfl
    intro i _
    have hm := p.map_smul (v i j) (w i)
    simpa only [q, Rat.smul_def, smul_eq_mul, mul_comm] using hm.symm
  have hqsumReal : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hqsum
  have hqeqReal :
      ∑ i, (q i : ℝ) • rationalVectorCast (v i) = rationalVectorCast b := by
    funext j
    have hj := congrFun hqeq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] using (show (∑ i, (q i : ℝ) * (v i j : ℝ)) = (b j : ℝ) by
        exact_mod_cast hj)
  have hqw : ∀ i, (q i : ℝ) = w i := by
    intro i
    exact hind.eq_of_sum_eq_sum (s := Finset.univ)
      (hqsumReal.trans hsum.symm) (hqeqReal.trans heq.symm) i (Finset.mem_univ i)
  refine ⟨q, ?_, hqsum, hqeq⟩
  intro i
  exact_mod_cast (hqw i ▸ hpos i : 0 ≤ (q i : ℝ))

theorem rationalVectorCast_mem_convexHull_descend
    {J : Type*} {s : Set (J → ℚ)} {b : J → ℚ}
    (h : rationalVectorCast b ∈ convexHull ℝ (rationalVectorCast '' s)) :
    b ∈ convexHull ℚ s := by
  classical
  obtain ⟨I, hI, z, w, hz, hind, hpos, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let : Fintype I := hI
  have hv : ∀ i, ∃ v ∈ s, rationalVectorCast v = z i := by
    intro i
    exact hz (Set.mem_range_self i)
  choose v hv hvc using hv
  obtain ⟨q, hqpos, hqsum, hqeq⟩ :=
    exists_rat_convex_weights_of_affineIndependent v b w (fun i ↦ (hpos i).le)
      hsum (by simpa only [hvc] using heq) (by simpa only [hvc] using hind)
  exact mem_convexHull_of_exists_fintype q v hqpos hqsum hv hqeq

theorem mem_rationalCone_of_nonneg_real_solution
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (x : I → ℝ) (hxpos : ∀ i, 0 ≤ x i)
    (hxeq : ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    b ∈ PointedCone.hull ℚ (Set.range A) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, x i)
  have hNpos : (0 : ℝ) < N :=
    (Finset.sum_nonneg fun i _ ↦ hxpos i).trans_lt hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNrat : (N : ℚ) ≠ 0 := by exact_mod_cast hNne
  let scaled : J → ℚ := fun j ↦ b j / N
  let v : Option I → J → ℚ := fun i ↦ match i with
    | none => 0
    | some i => A i
  let w : Option I → ℝ := fun i ↦ match i with
    | none => 1 - (∑ i, x i) / N
    | some i => x i / N
  have hwpos : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none =>
      change 0 ≤ 1 - (∑ i, x i) / N
      exact sub_nonneg.mpr ((div_le_one hNpos).2 hN.le)
    | some i => exact div_nonneg (hxpos i) hNpos.le
  have hwsum : ∑ i, w i = 1 := by
    simp only [Fintype.sum_option, w, ← Finset.sum_div]
    ring
  have hweq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast scaled := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_option, w, v, rationalVectorCast_apply, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add, scaled, Rat.cast_div, Rat.cast_natCast]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hxeq]
  let s : Set (J → ℚ) := insert 0 (Set.range A)
  have hv : ∀ i, rationalVectorCast (v i) ∈ rationalVectorCast '' s := by
    intro i
    refine ⟨v i, ?_, rfl⟩
    cases i with
    | none => exact Set.mem_insert 0 _
    | some i => exact Set.mem_insert_of_mem 0 (Set.mem_range_self i)
  have hcReal : rationalVectorCast scaled ∈
      convexHull ℝ (rationalVectorCast '' s) :=
    mem_convexHull_of_exists_fintype w (fun i ↦ rationalVectorCast (v i))
      hwpos hwsum hv hweq
  have hcRat : scaled ∈ convexHull ℚ s :=
    rationalVectorCast_mem_convexHull_descend hcReal
  have hs : s ⊆ PointedCone.hull ℚ (Set.range A) := by
    intro a ha
    rcases ha with rfl | ha
    · exact Submodule.zero_mem _
    · exact PointedCone.subset_hull ha
  have hscaled : scaled ∈ PointedCone.hull ℚ (Set.range A) :=
    convexHull_min hs (PointedCone.convex _) hcRat
  have hscale : (N : ℚ) • scaled = b := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, scaled]
    field_simp
  rw [← hscale]
  exact PointedCone.smul_mem _ (Nat.cast_nonneg N) hscaled

theorem exists_nonneg_rat_solution_of_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  have hb := mem_rationalCone_of_nonneg_real_solution A b x hxpos hxeq
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℚ // 0 ≤ c}).1 hb
  refine ⟨fun i ↦ (q i : ℚ), fun i ↦ (q i).property, ?_⟩
  intro j
  have hj := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hj

theorem exists_nat_scaled_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℚ) * A i j = (D : ℚ) * b j := by
  obtain ⟨q, hqpos, hqeq⟩ := exists_nonneg_rat_solution_of_real A b h
  obtain ⟨D, hDpos, c, hc⟩ := exists_nat_mul_eq_nat q hqpos
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  calc
    ∑ i, (c i : ℚ) * A i j = ∑ i, ((D : ℚ) * q i) * A i j := by simp only [hc]
    _ = (D : ℚ) * ∑ i, q i * A i j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = (D : ℚ) * b j := by rw [hqeq]

theorem exists_nat_scaled_int_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℤ) (b : J → ℤ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = (D : ℤ) * b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  obtain ⟨D, hDpos, c, hc⟩ :=
    exists_nat_scaled_solution_of_nonneg_real
      (fun i j ↦ (A i j : ℚ)) (fun j ↦ (b j : ℚ))
      ⟨x, hxpos, by simpa using hxeq⟩
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  exact_mod_cast hc j

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

theorem exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hclosed : IsClosed (PointedCone.hull ℝ
      (Set.range (fun i j ↦ (A i j : ℝ))) : Set (J → ℝ)))
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) := by
  classical
  let C : ProperCone ℝ (J → ℝ) :=
    { toSubmodule := PointedCone.hull ℝ (Set.range (fun i j ↦ (A i j : ℝ)))
      isClosed' := hclosed }
  have houtside : -(fun j ↦ (u j : ℝ)) ∉ C := by
    intro hmem
    obtain ⟨x, hx⟩ :=
      (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).1 hmem
    have hreal : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
        ∀ j, ∑ i, x i * (A i j : ℝ) = ((-u j : ℤ) : ℝ) := by
      refine ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property, fun j ↦ ?_⟩
      have hj := congrFun hx j
      simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul,
        smul_eq_mul, Pi.neg_apply, Int.cast_neg] using hj
    obtain ⟨D, hD, c, hc⟩ :=
      exists_nat_scaled_int_solution_of_nonneg_real A (fun j ↦ -u j) hreal
    exact hno ⟨D, hD, c, fun j ↦ by simpa only [mul_neg, neg_mul] using hc j⟩
  obtain ⟨f, hf, hfu⟩ := C.hyperplane_separation_point houtside
  have hpos : 0 < f (fun j ↦ (u j : ℝ)) := by
    simpa only [map_neg, neg_neg, neg_lt_zero] using hfu
  refine ⟨(f (fun j ↦ (u j : ℝ)))⁻¹ • f.toLinearMap, ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · change 0 ≤ (f (fun j ↦ (u j : ℝ)))⁻¹ * f (fun j ↦ (A i j : ℝ))
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (hf _ (PointedCone.subset_hull (Set.mem_range_self i)))

theorem exists_normalized_nonneg_linear_of_no_nat_certificate
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) :=
  exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed A u
    (isClosed_pointedCone_hull_range _) hno

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}

lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}

section simplex_properties

lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties

lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}

section simplex_child

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}

lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child

section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}

lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.mk.inj_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}

lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}

lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}

lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}

lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}

lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}

lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)

lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_setOf_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_setOf_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}

lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}

lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}

lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_setOf_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}

lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}

lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_setOf_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness

section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_setOf_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake

lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}

section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

end induction_step

lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          rw [← h6, ← h6, ←h6, ← h6]
          exact h4 (Fin.ofNat _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_setOf_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      first
        | exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ I, (hcomp I).mp (h4 ▸ h3)⟩)
        | exact (hcomp I).mp (h4 ▸ h3)
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

variable {n : ℕ}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}

theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}

theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}

lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  haveI := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

private theorem weightSimplex_convex (J : Type*) [Fintype J] :
    Convex ℝ (weightSimplex J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    simpa using hab

private theorem weightSimplex_compact (J : Type*) [Fintype J] :
    IsCompact (weightSimplex J) := by
  have hc : IsClosed (weightSimplex J) := by
    change IsClosed ({w : J → ℝ | ∀ j, 0 ≤ w j} ∩ {w | ∑ j, w j = 1})
    have hn : IsClosed {w : J → ℝ | ∀ j, 0 ≤ w j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_apply j : Continuous (fun w : J → ℝ => w j))
    exact hn.inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro w hw
  constructor
  · exact hw.1
  · intro j
    calc
      w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ j)
      _ = 1 := hw.2

theorem exists_approximate_fixedPoint_of_weights
    {I J : Type*} [Fintype J] [Nonempty J]
    {K : Set (I → ℝ)} (hK : Convex ℝ K) (f : C(K, K))
    (a : J → K) (w : J → C(K, ℝ))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ x, ∑ j, w j x = 1)
    (s : Finset I) (ε : ℝ)
    (hclose : ∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| ≤ ε) :
    ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
  classical
  let D := weightSimplex J
  let b : D → K := fun v =>
    ⟨∑ j, v.val j • (a j).val,
      hK.sum_mem (fun j _ => v.property.1 j) v.property.2 (fun j _ => (a j).property)⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  let q : K → D := fun x => ⟨fun j => w j x, (fun j => hw0 j x), hw1 x⟩
  have hq : Continuous q := by
    exact (continuous_pi fun j => (w j).continuous).subtype_mk _
  let g : C(D, D) := ⟨fun v => q (f (b v)), hq.comp (f.continuous.comp hb)⟩
  have hDne : D.Nonempty := by
    let j₀ : J := Classical.choice inferInstance
    refine ⟨Pi.single j₀ 1, ?_, ?_⟩
    · intro j
      by_cases h : j = j₀ <;> simp [h]
    · simp
  obtain ⟨v, hv⟩ := brouwer_fixed_point D (weightSimplex_convex J)
    (weightSimplex_compact J) hDne g
  let x := b v
  have hwv (j : J) : w j (f x) = v.val j := congrArg (fun t : D => t.val j) hv
  refine ⟨x, fun i hi => ?_⟩
  have hx : x.val i - (f x).val i = ∑ j, v.val j * ((a j).val i - (f x).val i) := by
    change (∑ j, v.val j • (a j).val) i - (f x).val i = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, v.property.2, one_mul]
  rw [abs_sub_comm, hx]
  calc
    |∑ j, v.val j * ((a j).val i - (f x).val i)|
        ≤ ∑ j, |v.val j * ((a j).val i - (f x).val i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, v.val j * |(a j).val i - (f x).val i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (v.property.1 j)]
    _ ≤ ∑ j, v.val j * ε := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v.val j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left
          (hclose (f x) j (by rwa [hwv]) i hi) (v.property.1 j)
    _ = ε := by rw [← Finset.sum_mul, v.property.2, one_mul]

theorem exists_finite_partition_weights {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : K → Set K := fun a => {x | ∀ i ∈ s, |a.val i - x.val i| < ε}
  have hUo : ∀ a, IsOpen (U a) := by
    intro a
    have hUa : U a = ⋂ i ∈ s, {x : K | |a.val i - x.val i| < ε} := by
      ext x
      simp [U]
    rw [hUa]
    apply isOpen_biInter_finset
    intro i hi
    exact isOpen_lt (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).abs continuous_const
  have hUc : (univ : Set K) ⊆ ⋃ a, U a := by
    intro x hx
    refine mem_iUnion.mpr ⟨x, ?_⟩
    intro i hi
    simpa using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
  have htc : (univ : Set K) ⊆ ⋃ a : t, U a.val := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hax⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : t => U a.val) (fun a => hUo a.val) htc
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, (fun j => (e j).val), (fun j => w (e j)), ?_, ?_, ?_⟩
  · intro x j
    exact w.nonneg (e j) x
  · intro x
    change ∑ j, w (e j) x = 1
    calc
      ∑ j, w (e j) x = ∑ a : t, w a x := e.sum_comp (fun a => w a x)
      _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  · intro x j hj i hi
    exact hw (e j) (subset_closure hj) i hi

theorem exists_finite_partition_weights_nonempty {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  obtain ⟨n, a, w, hw0, hw1, hwa⟩ := exists_finite_partition_weights hK s hε
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hne
    simpa using hw1 ⟨x, hx⟩
  exact ⟨n, hn, a, w, hw0, hw1, hwa⟩

theorem compact_approx_limit {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (_hne : K.Nonempty) (f : K → (I → ℝ)) (hf : Continuous f)
    (happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |f x i - x.val i| ≤ ε) :
    ∃ x : K, f x = x.val := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : (I × {ε : ℝ // 0 < ε}) → Set K :=
    fun p => {x | |f x p.1 - x.val p.1| ≤ p.2.val}
  have hclosed (p : I × {ε : ℝ // 0 < ε}) : IsClosed (C p) := by
    exact isClosed_le
      (((continuous_apply p.1).comp hf).sub
        ((continuous_apply p.1).comp continuous_subtype_val)).abs continuous_const
  have hfinite (s : Finset (I × {ε : ℝ // 0 < ε})) :
      (⋂ p ∈ s, C p).Nonempty := by
    let es : Finset ℝ := insert 1 (s.image fun p => p.2.val)
    have hes : es.Nonempty := ⟨1, by simp [es]⟩
    have he : 0 < es.min' hes := by
      rw [Finset.lt_min'_iff]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        exact p.2.property
    obtain ⟨x, hx⟩ := happrox (s.image Prod.fst) (es.min' hes) he
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro p hp
    exact (hx p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)).trans
      (Finset.min'_le es p.2.val (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨x, funext fun i => ?_⟩
  have hzero : |f x i - x.val i| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [C, Set.mem_ofPred_eq, zero_add] using
      (Set.mem_iInter.mp hx (i, ⟨ε, hε⟩))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

theorem compact_convex_fixedPoint {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : C(K, K)) : ∃ x : K, f x = x := by
  have happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
    intro s ε hε
    obtain ⟨n, hn, a, w, hw0, hw1, hwa⟩ :=
      exists_finite_partition_weights_nonempty hKcompact hKne s hε
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact exists_approximate_fixedPoint_of_weights hKconvex f a w
      (fun j x => hw0 x j) hw1 s ε
      (fun x j hj i hi => (hwa x j hj i hi).le)
  obtain ⟨x, hx⟩ := compact_approx_limit hKcompact hKne
    (fun x => (f x).val) (continuous_subtype_val.comp f.continuous) happrox
  exact ⟨x, Subtype.ext hx⟩

theorem compact_convex_fixedPoint_of_continuous {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x : K, f x = x :=
  compact_convex_fixedPoint hKcompact hKconvex hKne ⟨f, hf⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixMultiplication.AuxiliarySeparation

open Algebra

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem exists_catalyst_of_completion_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (m k : ℕ) (d X Y s : S) (hXY : X ≤ Y)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      GrothendieckAddGroup.of Y - GrothendieckAddGroup.of X +
        GrothendieckAddGroup.of (d * s) - k • GrothendieckAddGroup.of s) :
    ∃ D : S, D + (m : S) + d * s ≤ D + (k : S) * s := by
  let η : S →+ GrothendieckAddGroup S := GrothendieckAddGroup.of
  have hm : η (m : S) = m • η 1 := by
    rw [← nsmul_one m, map_nsmul]
  have hk : η ((k : S) * s) = k • η s := by
    rw [← nsmul_eq_mul, map_nsmul]
  have heq' : η ((m : S) + Y + d * s) = η (X + (k : S) * s) := by
    simp only [map_add, hm, hk]
    change -(m : ℤ) • η 1 = η Y - η X + η (d * s) - k • η s at heq
    simp only [neg_zsmul, natCast_zsmul] at heq
    calc
      m • η 1 + η Y + η (d * s) =
          m • η 1 + (η Y - η X + η (d * s) - k • η s) + η X + k • η s := by abel
      _ = m • η 1 + -(m • η 1) + η X + k • η s := by rw [← heq]
      _ = η X + k • η s := by abel
  obtain ⟨C, hC⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).exists_of_eq heq'
  refine ⟨(C : S) + Y, ?_⟩
  calc
    ((C : S) + Y) + (m : S) + d * s = (C : S) + ((m : S) + Y + d * s) := by ac_rfl
    _ = (C : S) + (X + (k : S) * s) := hC
    _ ≤ (C : S) + (Y + (k : S) * s) :=
      hadd _ _ _ _ le_rfl (hadd _ _ _ _ hXY le_rfl)
    _ = ((C : S) + Y) + (k : S) * s := by ac_rfl

theorem exists_catalyst_of_completion_sum_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    {I : Type*} [Fintype I] (m k : ℕ) (d : S)
    (n : I → ℕ) (X Y Z : I → S) (hXY : ∀ i, X i ≤ Y i)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      ∑ i, n i • (GrothendieckAddGroup.of (Y i) - GrothendieckAddGroup.of (X i) +
        GrothendieckAddGroup.of (d * Z i) - k • GrothendieckAddGroup.of (Z i))) :
    ∃ D : S, D + (m : S) + d * (∑ i, n i • Z i) ≤
      D + (k : S) * (∑ i, n i • Z i) := by
  classical
  have hnsmul (a b : S) (hab : a ≤ b) (l : ℕ) : l • a ≤ l • b := by
    induction l with
    | zero => simp
    | succ l ih => simpa only [succ_nsmul] using hadd _ _ _ _ ih hab
  have hsum (t : Finset I) : ∑ i ∈ t, n i • X i ≤ ∑ i ∈ t, n i • Y i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simpa only [Finset.sum_insert hi] using
        hadd _ _ _ _ (hnsmul (X i) (Y i) (hXY i) (n i)) ih
  apply exists_catalyst_of_completion_eq hadd m k d
    (∑ i, n i • X i) (∑ i, n i • Y i) (∑ i, n i • Z i) (hsum Finset.univ)
  convert heq using 1
  all_goals try with_reducible_and_instances rfl
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum, map_nsmul, Finset.mul_sum, mul_smul_comm, ← smul_comm k]
  rw [Finset.smul_sum]

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

theorem linearCombination_finiteCoordinateState {S : Type*}
    (H : Finset S) (L : (H → ℝ) →ₗ[ℝ] ℝ) (v : S →₀ ℤ) :
    Finsupp.linearCombination ℤ (finiteCoordinateState H L) v =
      L (fun j : H ↦ (v j : ℝ)) := by
  classical
  induction v using Finsupp.induction with
  | zero =>
    simp only [map_zero, Finsupp.zero_apply, Int.cast_zero]
    exact (L.map_zero).symm
  | single_add x n v _ _ ih =>
    rw [map_add, Finsupp.linearCombination_single, ih]
    have hsingle :
        (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) =
          n • (fun j : H ↦ if (j : S) = x then (1 : ℝ) else 0) := by
      funext j
      by_cases hj : (j : S) = x
      · simp [hj]
      · simp [hj]
    have hadd :
        (fun j : H ↦ ((Finsupp.single x n + v) j : ℝ)) =
          (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) +
            (fun j : H ↦ (v j : ℝ)) := by
      funext j
      simp
    rw [hadd, map_add, hsingle, map_zsmul]
    rfl

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem normalizedStates_isClosed (R : S → ℝ) (d : S) (k : ℝ) :
    IsClosed (normalizedStates R d k) := by
  unfold normalizedStates
  have hb : IsClosed {f : S → ℝ | ∀ x, 0 ≤ f x ∧ f x ≤ R x} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro x
    exact (isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_le (continuous_apply x) continuous_const)
  have hn : IsClosed {f : S → ℝ | f 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have ha : IsClosed {f : S → ℝ | ∀ x y, f (x + y) = f x + f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y))
        ((continuous_apply x).add (continuous_apply y))
  have hm : IsClosed {f : S → ℝ | ∀ x y, x ≤ y → f x ≤ f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply x) (continuous_apply y)
  have hd : IsClosed {f : S → ℝ | ∀ x, k * f x ≤ f (d * x)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_const.mul (continuous_apply x)) (continuous_apply (d * x))
  exact hb.inter (hn.inter (ha.inter (hm.inter hd)))

theorem normalizedStates_isCompact (R : S → ℝ) (d : S) (k : ℝ) :
    IsCompact (normalizedStates R d k) := by
  apply (isCompact_univ_pi (fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x))).of_isClosed_subset
    (normalizedStates_isClosed R d k)
  intro f hf x _
  exact hf.1 x

theorem normalizedStates_convex (R : S → ℝ) (d : S) (k : ℝ) :
    Convex ℝ (normalizedStates R d k) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ a * f x + b * g x ∧ a * f x + b * g x ≤ R x
    constructor
    · exact add_nonneg (mul_nonneg ha (hf.1 x).1) (mul_nonneg hb (hg.1 x).1)
    · calc
        a * f x + b * g x ≤ a * R x + b * R x :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 x).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 x).2 hb)
        _ = R x := by rw [← add_mul, hab, one_mul]
  · change a * f 1 + b * g 1 = 1
    rw [hf.2.1, hg.2.1, mul_one, mul_one, hab]
  · intro x y
    change a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 x y hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 x y hxy) hb)
  · intro x
    change k * (a * f x + b * g x) ≤ a * f (d * x) + b * g (d * x)
    calc
      k * (a * f x + b * g x) = a * (k * f x) + b * (k * g x) := by ring
      _ ≤ a * f (d * x) + b * g (d * x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 x) ha)
          (mul_le_mul_of_nonneg_left (hg.2.2.2.2 x) hb)

theorem state_zero {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) : f 0 = 0 := by
  have h := hf.2.2.1 0 0
  rw [zero_add] at h
  linarith

theorem state_nat_mul {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) (n : ℕ) (x : S) :
    f ((n : S) * x) = (n : ℝ) * f x := by
  induction n with
  | zero => simp [state_zero hf]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf.2.2.1, ih]
    push_cast
    ring

theorem state_one_le {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) {z : S} (hz : 1 ≤ z) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 1 z hz

theorem state_rescale {R : S → ℕ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates (fun x => (R x : ℝ)) d k) (z : S)
    (hz : 1 ≤ z)
    (hmulmono : ∀ x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ x : S, z * x ≤ (R x : S) * z) :
    (fun x => f (z * x) / f z) ∈ normalizedStates (fun x => (R x : ℝ)) d k := by
  have hfz : 0 < f z := lt_of_lt_of_le zero_lt_one (state_one_le hf hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨div_nonneg (hf.1 (z * x)).1 hfz.le, ?_⟩
    apply (div_le_iff₀ hfz).mpr
    have h := hf.2.2.2.1 (z * x) ((R x : S) * z) (hdom x)
    simpa only [state_nat_mul hf] using h
  · simp [mul_one, ne_of_gt hfz]
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 _ _ (hmulmono x y hxy)) hfz.le
  · intro x
    have h := hf.2.2.2.2 (z * x)
    have hc : d * (z * x) = z * (d * x) := by ring
    rw [hc] at h
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h hfz.le

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]

theorem normalizedTranslate_continuousOn {K : Set (S → ℝ)} (z : S)
    (hz : ∀ f ∈ K, f z ≠ 0) :
    Continuous (fun f : K => normalizedTranslate z f.val) := by
  apply continuous_pi
  intro x
  exact ((continuous_apply (z * x)).comp continuous_subtype_val).div
    ((continuous_apply z).comp continuous_subtype_val) (fun f => hz f.val f.property)

theorem frozenConstraint_isClosed (z : S) (c : ℝ) :
    IsClosed (frozenConstraint z c) := by
  unfold frozenConstraint
  simp only [ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem frozenSlice_isCompact {C : Set (S → ℝ)} (hC : IsCompact C) (z : S) (c : ℝ) :
    IsCompact (frozenSlice C z c) :=
  hC.inter_right (frozenConstraint_isClosed z c)

theorem frozenConstraint_convex (z : S) (c : ℝ) :
    Convex ℝ (frozenConstraint z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem frozenSlice_convex {C : Set (S → ℝ)} (hC : Convex ℝ C) (z : S) (c : ℝ) :
    Convex ℝ (frozenSlice C z c) :=
  hC.inter (frozenConstraint_convex z c)

theorem normalizedTranslate_mem_frozenConstraint {z w : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) :
    normalizedTranslate w f ∈ frozenConstraint z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem frozenSlice_mapsTo_normalizedTranslate {C : Set (S → ℝ)} {z w : S} {c : ℝ}
    (hC : MapsTo (normalizedTranslate w) C C) :
    MapsTo (normalizedTranslate w) (frozenSlice C z c) (frozenSlice C z c) := by
  intro f hf
  exact ⟨hC hf.1, normalizedTranslate_mem_frozenConstraint hf.2⟩

theorem frozenConstraint_value {z : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) (hf1 : f 1 = 1) : f z = c := by
  simpa only [mul_one, hf1] using hf 1

theorem normalizedTranslate_eq_mem_frozenConstraint {z : S} {f : S → ℝ}
    (hfz : f z ≠ 0) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) := by
  intro x
  have hx : f (z * x) / f z = f x := congrFun hf x
  exact (div_eq_iff hfz).mp hx |>.trans (mul_comm _ _)

theorem normalizedTranslate_eq_nonzero {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) : f z ≠ 0 := by
  intro hfz
  have hx := congrFun hf 1
  simp [normalizedTranslate, hfz, hf1] at hx

theorem normalizedTranslate_eq_mem_frozenConstraint_of_normalized {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) :=
  normalizedTranslate_eq_mem_frozenConstraint (normalizedTranslate_eq_nonzero hf1 hf) hf

theorem normalizedTranslate_eq_mem_frozenSlice {C : Set (S → ℝ)} {z : S} {f : S → ℝ}
    (hfC : f ∈ C) (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenSlice C z (f z) :=
  ⟨hfC, normalizedTranslate_eq_mem_frozenConstraint_of_normalized hf1 hf⟩

theorem exists_finite_multiplicative_slice {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K)
    (t : Finset {z : S // z ≠ 0}) :
    ∃ C : Set (S → ℝ), C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) C C) ∧
      ∀ f ∈ C, ∀ z ∈ t, ∀ x, f (z.val * x) = f z.val * f x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨K, Subset.rfl, hKne, hKcompact, hKconvex, hKmap, by simp⟩
  | @insert z t hzt ih =>
      obtain ⟨C, hCK, hCne, hCcompact, hCconvex, hCmap, hCt⟩ := ih
      let P : C → C := fun f =>
        ⟨normalizedTranslate z.val f.val, hCmap z.val z.property f.property⟩
      have hP : Continuous P := by
        apply Continuous.subtype_mk
        exact normalizedTranslate_continuousOn z.val
          (fun f hf => hKnonzero f (hCK hf) z.val z.property)
      obtain ⟨g, hg⟩ := compact_convex_fixedPoint_of_continuous
        hCcompact hCconvex hCne P hP
      have hg' : normalizedTranslate z.val g.val = g.val := congrArg Subtype.val hg
      let c : ℝ := g.val z.val
      let D := frozenSlice C z.val c
      have hDC : D ⊆ C := fun _ hf => hf.1
      have hDK : D ⊆ K := hDC.trans hCK
      refine ⟨D, hDK, ?_, frozenSlice_isCompact hCcompact z.val c,
        frozenSlice_convex hCconvex z.val c, ?_, ?_⟩
      · exact ⟨g.val, normalizedTranslate_eq_mem_frozenSlice g.property
          (hKnorm g.val (hCK g.property)) hg'⟩
      · intro w hw
        exact frozenSlice_mapsTo_normalizedTranslate (hCmap w hw)
      · intro f hf w hw x
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · have hfc : f w.val = c := frozenConstraint_value hf.2 (hKnorm f (hDK hf))
          rw [hfc]
          exact hf.2 x
        · exact hCt f (hDC hf) w hwt x

theorem exists_multiplicative_of_invariant_states {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1) (hKzero : ∀ f ∈ K, f 0 = 0)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K) :
    ∃ f ∈ K, ∀ x y, f (x * y) = f x * f y := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let F : {z : S // z ≠ 0} → Set K :=
    fun z => {f | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
  have hFclosed (z : {z : S // z ≠ 0}) : IsClosed (F z) := by
    change IsClosed {f : K | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply (z.val * x)).comp continuous_subtype_val)
        (((continuous_apply z.val).comp continuous_subtype_val).mul
          ((continuous_apply x).comp continuous_subtype_val))
  have hFfinite (t : Finset {z : S // z ≠ 0}) : (⋂ z ∈ t, F z).Nonempty := by
    obtain ⟨C, hCK, hCne, _, _, _, hCt⟩ := exists_finite_multiplicative_slice
      hKcompact hKconvex hKne hKnorm hKnonzero hKmap t
    obtain ⟨f, hf⟩ := hCne
    refine ⟨⟨f, hCK hf⟩, ?_⟩
    simp only [mem_iInter]
    intro z hz
    exact hCt f hf z hz
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hFclosed hFfinite
  refine ⟨f.val, f.property, fun x y => ?_⟩
  by_cases hx : x = 0
  · simp [hx, hKzero f.val f.property]
  · exact mem_iInter.mp hf ⟨x, hx⟩ y

theorem normalizedStates_exists_multiplicative [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ f ∈ normalizedStates (fun x => (R x : ℝ)) d k,
      ∀ x y, f (x * y) = f x * f y := by
  apply exists_multiplicative_of_invariant_states
    (normalizedStates_isCompact _ d k) (normalizedStates_convex _ d k) hne
  · exact fun _ hf => hf.2.1
  · exact fun _ hf => state_zero hf
  · intro f hf z hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (state_one_le hf (hunit z hz)))
  · intro z hz f hf
    exact state_rescale hf z (hunit z hz) (hmulmono z) (hdom z)

theorem exists_monotone_semiringHom_of_normalizedStates [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ R x) ∧ k ≤ χ d := by
  obtain ⟨f, hf, hfmul⟩ :=
    normalizedStates_exists_multiplicative R d k hunit hmulmono hdom hne
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := state_zero hf
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hfmul }
  refine ⟨χ, ?_, hf.1, ?_⟩
  · intro x y hxy
    exact hf.2.2.2.1 x y hxy
  · simpa only [χ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      mul_one, hf.2.1] using hf.2.2.2.2 1

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

omit [CommSemiring S] [Preorder S] in
theorem statePairing_apply (f : S → ℝ) (v : S →₀ ℤ) :
    statePairing f v = ∑ x ∈ v.support, (v x : ℝ) * f x := by
  simp [statePairing, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
theorem continuous_statePairing (v : S →₀ ℤ) :
    Continuous (fun f : S → ℝ ↦ statePairing f v) := by
  simp only [statePairing_apply]
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)

theorem normalizedStates_iff_stateConstraint (R : S → ℕ) (d : S) (k : ℕ)
    (f : S → ℝ) :
    f ∈ normalizedStates (fun x ↦ (R x : ℝ)) d k ↔
      f 1 = 1 ∧ ∀ c : StateConstraint S, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  constructor
  · intro hf
    refine ⟨hf.2.1, ?_⟩
    intro c
    cases c with
    | lower x => simpa [stateConstraintVector] using (hf.1 x).1
    | upper x =>
      simp only [stateConstraintVector, map_sub, statePairing_single, Int.cast_natCast,
        Int.cast_one, one_mul, hf.2.1, mul_one, sub_nonneg]
      exact (hf.1 x).2
    | addPos x y => simp [stateConstraintVector, hf.2.2.1]
    | addNeg x y => simp [stateConstraintVector, hf.2.2.1]
    | order x y h => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.1 x y h
    | detector x => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.2 x
  · rintro ⟨hn, hc⟩
    refine ⟨?_, hn, ?_, ?_, ?_⟩
    · intro x
      constructor
      · simpa [stateConstraintVector] using hc (.lower x)
      · simpa [stateConstraintVector, hn, sub_nonneg] using hc (.upper x)
    · intro x y
      have hp := hc (.addPos x y)
      have hm := hc (.addNeg x y)
      simp [stateConstraintVector] at hp hm
      linarith
    · intro x y hxy
      simpa [stateConstraintVector, sub_nonneg] using hc (.order x y hxy)
    · intro x
      simpa [stateConstraintVector, sub_nonneg] using hc (.detector x)

theorem stateConstraintLower_le_upper (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (c : StateConstraint S) :
    stateConstraintLower c ≤ stateConstraintUpper R c := by
  cases c with
  | lower x => exact hzero x
  | upper x => exact hbound x
  | order _ _ h => exact h
  | addPos _ _ => exact le_rfl
  | addNeg _ _ => exact le_rfl
  | detector _ => exact le_rfl

theorem stateConstraintVector_completion (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) :
    Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))
        (stateConstraintVector R d k c) =
      Algebra.GrothendieckAddGroup.of (stateConstraintUpper R c) -
        Algebra.GrothendieckAddGroup.of (stateConstraintLower c) +
      Algebra.GrothendieckAddGroup.of (d * stateConstraintDetector c) -
        k • Algebra.GrothendieckAddGroup.of (stateConstraintDetector c) := by
  classical
  have hcast (n : ℕ) : Algebra.GrothendieckAddGroup.of (n : S) =
      n • Algebra.GrothendieckAddGroup.of (1 : S) := by
    rw [← nsmul_one, map_nsmul]
  cases c <;>
    simp [stateConstraintVector, stateConstraintLower, stateConstraintUpper,
      stateConstraintDetector, hcast, Nat.cast_smul_eq_nsmul, map_add] <;> abel

theorem no_stateConstraint_certificate (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) :
    ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∑ i, n i • stateConstraintVector R d k (cs i) =
        -(m : ℤ) • Finsupp.single (1 : S) (1 : ℤ) := by
  classical
  rintro ⟨m, hm, n, hn⟩
  have heq := congrArg
    (Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))) hn
  simp only [map_sum, map_nsmul, map_smul, Finsupp.linearCombination_single,
    one_smul, stateConstraintVector_completion] at heq
  obtain ⟨D, hD⟩ := exists_catalyst_of_completion_sum_eq hadd m k d n
    (fun i ↦ stateConstraintLower (cs i)) (fun i ↦ stateConstraintUpper R (cs i))
    (fun i ↦ stateConstraintDetector (cs i))
    (fun i ↦ stateConstraintLower_le_upper R hzero hbound (cs i)) heq.symm
  exact hno D _ m hm hD

theorem finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) (H : Finset S) (hOne : (1 : S) ∈ H)
    (hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H) :
    ∃ f : S → ℝ, f 1 = 1 ∧
      (∀ i, 0 ≤ statePairing f (stateConstraintVector R d k (cs i))) ∧
      ∀ x ∉ H, f x = 0 := by
  classical
  let A : I → H → ℤ := fun i j ↦ stateConstraintVector R d k (cs i) j
  let u : H → ℤ := fun j ↦ (Finsupp.single (1 : S) (1 : ℤ)) j
  have hcert : ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∀ j, ∑ i, (n i : ℤ) * A i j = -(m : ℤ) * u j := by
    rintro ⟨m, hm, n, hn⟩
    apply no_stateConstraint_certificate R d k hzero hbound hadd hno cs
    refine ⟨m, hm, n, ?_⟩
    ext x
    by_cases hx : x ∈ H
    · have heq := hn ⟨x, hx⟩
      by_cases hx1 : (1 : S) = x <;>
        simpa [A, u, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, zsmul_eq_mul, Finsupp.single_apply, hx1] using heq
    · have hz : ∀ i, stateConstraintVector R d k (cs i) x = 0 := by
        intro i
        apply Finsupp.notMem_support_iff.mp
        exact fun h ↦ hx (hH i h)
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        hz, smul_zero, Finset.sum_const_zero]
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hx hOne
      simp [hx1]
  obtain ⟨L, hLu, hLA⟩ :=
    exists_normalized_nonneg_linear_of_no_nat_certificate A u hcert
  let f := finiteCoordinateState H L
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq := linearCombination_finiteCoordinateState H L
      (Finsupp.single (1 : S) (1 : ℤ))
    simpa [f, u] using heq.trans hLu
  · intro i
    simpa only [statePairing, f, linearCombination_finiteCoordinateState, A] using hLA i
  · intro x hx
    exact finiteCoordinateState_eq_zero_of_not_mem H L hx

theorem bounded_finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    (F : Finset (StateConstraint S)) :
    ∃ f : S → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
      ∀ c ∈ F, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  let H : Finset S := insert 1 (F.biUnion fun c ↦ (stateConstraintVector R d k c).support)
  have hOne : (1 : S) ∈ H := Finset.mem_insert_self _ _
  let cs : F ⊕ (Bool × H) → StateConstraint S
    | .inl c => c
    | .inr (false, x) => .lower x
    | .inr (true, x) => .upper x
  have hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H := by
    intro i a ha
    cases i with
    | inl c =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨c, c.property, ha⟩)
    | inr i =>
      rcases i with ⟨tag, x⟩
      by_contra hnot
      have ha1 : a ≠ 1 := by
        rintro rfl
        exact hnot hOne
      have hax : a ≠ (x : S) := by
        rintro rfl
        exact hnot x.property
      have ha0 := Finsupp.mem_support_iff.mp ha
      cases tag <;>
        simp [cs, stateConstraintVector, ha1, hax] at ha0
  obtain ⟨f, hf1, hfc, hfzero⟩ :=
    finite_stateConstraint_solution R d k hzero hbound hadd hno cs H hOne hH
  refine ⟨f, ?_, hf1, ?_⟩
  · intro x
    by_cases hx : x ∈ H
    · have hlo := hfc (.inr (false, ⟨x, hx⟩))
      have hhi := hfc (.inr (true, ⟨x, hx⟩))
      constructor
      · simpa [cs, stateConstraintVector] using hlo
      · simpa [cs, stateConstraintVector, hf1, sub_nonneg] using hhi
    · rw [hfzero x hx]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro c hc
    exact hfc (.inl ⟨c, hc⟩)

theorem normalizedStates_nonempty_of_no_catalyst (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s) :
    (normalizedStates (fun x ↦ (R x : ℝ)) d k).Nonempty := by
  let B : Set (S → ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ R x}
  let K : Set (S → ℝ) := B ∩ {f | f 1 = 1}
  let t : StateConstraint S → Set (S → ℝ) :=
    fun c ↦ {f | 0 ≤ statePairing f (stateConstraintVector R d k c)}
  have hBcompact : IsCompact B :=
    isCompact_pi_infinite (fun x ↦ isCompact_Icc (a := (0 : ℝ)) (b := (R x : ℝ)))
  have hKcompact : IsCompact K :=
    hBcompact.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have htclosed : ∀ c, IsClosed (t c) := fun c ↦
    isClosed_le continuous_const (continuous_statePairing (stateConstraintVector R d k c))
  have hfinite : ∀ F : Finset (StateConstraint S), (K ∩ ⋂ c ∈ F, t c).Nonempty := by
    intro F
    obtain ⟨f, hfb, hf1, hfc⟩ :=
      bounded_finite_stateConstraint_solution R d k hzero hbound hadd hno F
    refine ⟨f, ⟨hfb, hf1⟩, ?_⟩
    simp only [Set.mem_iInter]
    exact hfc
  obtain ⟨f, hfK, hft⟩ := hKcompact.inter_iInter_nonempty t htclosed hfinite
  refine ⟨f, (normalizedStates_iff_stateConstraint R d k f).mpr ?_⟩
  exact ⟨hfK.2, fun c ↦ Set.mem_iInter.mp hft c⟩

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (K : Type*) [Field K] [Algebra F K] [IsAlgClosed K]

theorem exists_specialization {V : Type*} [Finite V] (a : V → E) :
    ∃ b : V → K, ∀ p : MvPolynomial V F, MvPolynomial.aeval a p = 0 →
      MvPolynomial.aeval b p = 0 := by
  let I := MvPolynomial.vanishingIdeal F {a}
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top (inferInstance : I.IsPrime))
  obtain ⟨b, hb⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨b, fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff b p).mp ?_⟩
  rw [← hb]
  exact hIJ ((MvPolynomial.mem_vanishingIdeal_singleton_iff a p).mpr hp)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open MvPolynomial

variable {K : Type*} [Field K] {ι Shape : Type*} {P : Shape → Type*}

private theorem aeval_ground {L τ : Type*} [Field L] [Algebra K L]
    (a : τ → K) (p : MvPolynomial τ K) :
    aeval (algebraMap K L ∘ a) p = algebraMap K L (aeval a p) :=
  (eval₂_comp _ _ _).symm

private theorem eval_projectedCoeffs {L : Type*} [Field L] [Algebra K L]
    (φ : Module.Dual K L) (p : MvPolynomial ι L) (x : ι → K) :
    eval x (∑ m ∈ p.support, monomial m (φ (p.coeff m))) =
      φ (eval (algebraMap K L ∘ x) p) := by
  classical
  rw [map_sum, eval_eq (algebraMap K L ∘ x), map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial]
  let t := ∏ i ∈ m.support, x i ^ m i
  have h : ∏ i ∈ m.support, (algebraMap K L ∘ x) i ^ m i = algebraMap K L t := by
    simp [t]
  rw [h, mul_comm (p.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm t]
  rfl

theorem mem_polynomialFamilyClosure_baseChange_iff (L : Type*) [Field L] [Algebra K L]
    [Infinite K] (coords : (s : Shape) → ι → MvPolynomial (P s) K) (x : ι → K) :
    algebraMap K L ∘ x ∈ zeroLocus L (vanishingIdeal L (polynomialFamilyImage L coords)) ↔
      x ∈ zeroLocus K (vanishingIdeal K (polynomialFamilyImage K coords)) := by
  constructor
  · intro hx p hp
    have hident (s : Shape) : bind₁ (coords s) p = 0 := by
      apply MvPolynomial.funext
      intro a
      change aeval a _ = aeval a _
      rw [map_zero, aeval_bind₁]
      exact hp _ ⟨s, a, rfl⟩
    have hmem : map (algebraMap K L) p ∈ vanishingIdeal L (polynomialFamilyImage L coords) := by
      rintro _ ⟨s, a, rfl⟩
      change eval _ (map _ _) = 0
      rw [eval_map]
      change aeval (fun i ↦ aeval a (coords s i)) p = 0
      rw [← aeval_bind₁, hident, map_zero]
    apply (algebraMap K L).injective
    rw [map_zero, ← aeval_ground]
    exact (eval_map _ _ _).symm.trans (hx _ hmem)
  · intro hx p hp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro φ
    change φ (eval (algebraMap K L ∘ x) p) = 0
    rw [← eval_projectedCoeffs]
    apply hx
    rintro _ ⟨s, a, rfl⟩
    change eval _ _ = 0
    rw [eval_projectedCoeffs]
    have heval : eval (algebraMap K L ∘ (fun i ↦ aeval a (coords s i))) p = 0 := by
      apply hp
      exact ⟨s, algebraMap K L ∘ a, _root_.funext fun i ↦ aeval_ground a (coords s i)⟩
    rw [heval, map_zero]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I : Type*} [Field F]

theorem registerPolynomial_compile (e : Expression F I) :
    registerPolynomial e.compile.program e.compile.output = expressionPolynomial e := by
  induction e <;> simp_all [Expression.compile, expressionPolynomial, gatePolynomial,
    registerPolynomial_append_old, registerPolynomial_append_new]

private theorem registerPolynomial_compileFinFamily (n : ℕ) (f : Fin n → Expression F I)
    (i : Fin n) :
    registerPolynomial (Expression.compileFinFamily n f).program
      ((Expression.compileFinFamily n f).output i) = expressionPolynomial (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Expression.compileFinFamily, registerPolynomial_append_old, registerPolynomial_compile]
    · simp [Expression.compileFinFamily, registerPolynomial_append_new, ih]

theorem registerPolynomial_compileFamily {O : Type*} [Fintype O]
    (f : O → Expression F I) (i : O) :
    registerPolynomial (Expression.compileFamily f).program ((Expression.compileFamily f).output i)
      = expressionPolynomial (f i) := by
  simp [Expression.compileFamily, registerPolynomial_compileFinFamily]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic MvPolynomial

variable {F σ ρ : Type*}

variable [Field F]

theorem DegreeBorderSizeAtMost.mono {d s t : ℕ} {f : MvPolynomial σ F}
    (h : DegreeBorderSizeAtMost d s f) (hst : s ≤ t) : DegreeBorderSizeAtMost d t f := by
  apply zeroLocus_anti_mono (vanishingIdeal_anti_mono ?_) h
  rintro v ⟨r, p, o, hp, hv⟩
  exact ⟨r, p, o, hp.trans hst, hv⟩

theorem degreeBorderSize_le_iff (d s : ℕ) (f : MvPolynomial σ F) :
    degreeBorderSize d f ≤ s ↔ DegreeBorderSizeAtMost d s f := by
  classical
  exact ⟨fun h ↦ (Nat.find_spec (exists_degreeBorderSizeAtMost d f)).mono h, Nat.find_min' (exists_degreeBorderSizeAtMost d f)⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Gate.eval_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {σ A B : Type*}

private theorem labelProgram_cost {r : ℕ} (p : Program Unit σ r) (a : Fin r → A) :
    (labelProgram p a).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih =>
    cases g <;> simp only [labelProgram, labelGate, Program.cost_step, ih, Gate.cost]

private theorem exists_labelProgram [Zero A] {r : ℕ} (p : Program A σ r) :
    ∃ (q : Program Unit σ r) (a : Fin r → A), labelProgram q a = p := by
  induction p with
  | nil => exact ⟨.nil, Fin.elim0, rfl⟩
  | step p g ih =>
    obtain ⟨q, a, rfl⟩ := ih
    cases g with
    | constant c => exact ⟨q.step (.constant ()), Fin.cases c a, rfl⟩
    | input i => exact ⟨q.step (.input i), Fin.cases 0 a, rfl⟩
    | add i j => exact ⟨q.step (.add i j), Fin.cases 0 a, rfl⟩
    | sub i j => exact ⟨q.step (.sub i j), Fin.cases 0 a, rfl⟩
    | mul i j => exact ⟨q.step (.mul i j), Fin.cases 0 a, rfl⟩

private theorem map_labelProgram_register [CommRing A] [CommRing B] (h : A →+* B)
    {r : ℕ} (q : Program Unit σ r) (a : Fin r → A) (i : Fin r) :
    MvPolynomial.map h (registerPolynomial (labelProgram q a) i) =
      registerPolynomial (labelProgram q (h ∘ a)) i := by
  induction q with
  | nil => exact Fin.elim0 i
  | step p g ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases g <;> simp [labelProgram, labelGate, gatePolynomial, ih, Function.comp_def]
    · exact ih (fun j ↦ a j.succ) j

private theorem aeval_circuitShapeCoordinates {K L : Type*} [Field K] [Field L] [Algebra K L]
    {s : ℕ} (d : ℕ) (q : CircuitShape σ s) (a : Fin q.registers → L)
    (i : DegreeMonomial σ d) :
    aeval a (circuitShapeCoordinates K d q i) =
      degreeCoefficientVector d (registerPolynomial (labelProgram q.program a) q.output) i := by
  let h : MvPolynomial (Fin q.registers) K →+* L := (aeval a).toRingHom
  have hm := map_labelProgram_register h q.program X q.output
  have ha : h ∘ X = a := _root_.funext fun j ↦ aeval_X a j
  rw [ha] at hm
  simpa only [circuitShapeCoordinates, degreeCoefficientVector, coeff_map, h, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    using congrArg (fun f : MvPolynomial σ L ↦ f.coeff i.val) hm

theorem mem_circuitCoefficientVectors_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d s : ℕ} {v : DegreeMonomial σ d → L} :
    v ∈ circuitCoefficientVectors L σ d s ↔
      ∃ (q : CircuitShape σ s) (a : Fin q.registers → L),
        (fun i ↦ aeval a (circuitShapeCoordinates K d q i)) = v := by
  constructor
  · rintro ⟨r, p, o, hp, rfl⟩
    obtain ⟨q, a, rfl⟩ := exists_labelProgram p
    let shape : CircuitShape σ s := ⟨r, q, o, (labelProgram_cost q a) ▸ hp⟩
    exact ⟨shape, a, _root_.funext (aeval_circuitShapeCoordinates (K := K) d shape a)⟩
  · rintro ⟨q, a, rfl⟩
    refine ⟨q.registers, labelProgram q.program a, q.output,
      (labelProgram_cost q.program a).trans_le q.cost_le, ?_⟩
    exact (_root_.funext (aeval_circuitShapeCoordinates (K := K) d q a)).symm

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

private theorem circuitCoefficientVectors_eq_image (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (d s : ℕ) :
    circuitCoefficientVectors L σ d s = polynomialFamilyImage L (@circuitShapeCoordinates σ K _ s d) := by
  ext v
  exact mem_circuitCoefficientVectors_iff (K := K)

theorem circuitClosure_map_iff {K L σ : Type*} [Field K] [Field L] [Algebra K L] [Infinite K]
    (d s : ℕ) (f : MvPolynomial σ K) :
    (degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) ∈
      zeroLocus L (vanishingIdeal L (circuitCoefficientVectors L σ d s))) ↔
    (degreeCoefficientVector d f ∈ zeroLocus K (vanishingIdeal K (circuitCoefficientVectors K σ d s))) := by
  have hmap : degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) =
      algebraMap K L ∘ degreeCoefficientVector d f := by
    funext m
    exact coeff_map _ _ _
  rw [hmap, circuitCoefficientVectors_eq_image K L, circuitCoefficientVectors_eq_image K K]
  exact mem_polynomialFamilyClosure_baseChange_iff L _ _

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

theorem degreeBorderSizeAtMost_map_iff {P F σ : Type*} [Field P] [Field F]
    [Algebra P F] (d s : ℕ) (f : MvPolynomial σ P) :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (algebraMap P F) f) ↔
      DegreeBorderSizeAtMost d s f := by
  let : Algebra P (AlgebraicClosure F) :=
    ((algebraMap F (AlgebraicClosure F)).comp (algebraMap P F)).toAlgebra
  let e : AlgebraicClosure P →ₐ[P] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure P) (AlgebraicClosure F) := e.toRingHom.toAlgebra
  have h := circuitClosure_map_iff (K := AlgebraicClosure P) (L := AlgebraicClosure F) d s
    (MvPolynomial.map (algebraMap P (AlgebraicClosure P)) f)
  unfold DegreeBorderSizeAtMost
  simp only [MvPolynomial.map_map] at h ⊢
  convert h using 3
  all_goals try with_reducible_and_instances rfl
  congr 2
  ext a
  exact (e.commutes a).symm

private theorem map_intCast_atMost_iff {σ : Type*} (d s : ℕ) (f : MvPolynomial σ ℤ)
    (P E : Type*) [Field P] [Field E] [Algebra P E] :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom E) f) ↔
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom P) f) := by
  have h := degreeBorderSizeAtMost_map_iff (F := E) d s (MvPolynomial.map (Int.castRingHom P) f)
  rwa [MvPolynomial.map_map, show (algebraMap P E).comp (Int.castRingHom P) =
    Int.castRingHom E from Subsingleton.elim _ _] at h

theorem degreeBorderSize_eq_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] {σ : Type*} (d : ℕ) (f : MvPolynomial σ ℤ) :
    degreeBorderSize d (MvPolynomial.map (Int.castRingHom F) f) =
      degreeBorderSize d (MvPolynomial.map (Int.castRingHom G) f) := by
  have equiv (s : ℕ) :
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom F) f) ↔
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom G) f) := by
    have compare (P : Type) [Field P] [Algebra P F] [Algebra P G] :=
      (map_intCast_atMost_iff d s f P F).trans (map_intCast_atMost_iff d s f P G).symm
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · let : Fact p.Prime := ⟨hp⟩
      let := ZMod.algebra F p
      let := ZMod.algebra G p
      exact compare (ZMod p)
    · let : CharZero F := (CharP.charP_zero_iff_charZero F).mp inferInstance
      let : CharZero G := (CharP.charP_zero_iff_charZero G).mp inferInstance
      exact compare ℚ
  apply le_antisymm <;> apply (degreeBorderSize_le_iff ..).mpr
  · exact (equiv _).mpr ((degreeBorderSize_le_iff ..).mp le_rfl)
  · exact (equiv _).mp ((degreeBorderSize_le_iff ..).mp le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
noncomputable section

variable {F I J : Type*} [Field F]

theorem registerPolynomial_mapSource (f : I → J ⊕ F) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapSource f) i =
      aeval (fun j => Sum.elim X C (f j) : I → MvPolynomial J F) (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g with
    | input j =>
      cases h : f j <;> simp [Program.mapSource, Gate.mapSource, gatePolynomial, h]
    | constant z => simp [Program.mapSource, Gate.mapSource, gatePolynomial]
    | add a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | sub a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | mul a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I O : Type*} [Field F]

theorem registerPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    registerPolynomial (Family.expressions e).program ((Family.expressions e).output o) =
      expressionPolynomial (e o) :=
  registerPolynomial_compileFamily e o

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
noncomputable section

variable {F I J O : Type*} [Field F]

theorem familyPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    familyPolynomial (Family.expressions e) o = expressionPolynomial (e o) :=
  registerPolynomial_expressions e o

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial

noncomputable section

variable {F σ : Type*} [Field F]

private theorem poly_sumFin {I : Type*} (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ t, expressionPolynomial (f t) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp only [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

private theorem componentGate_correct {r D : ℕ} (p : Program F σ r)
    (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    bind₁ (statePolynomial p) (expressionPolynomial (componentGate g k)) =
      homogeneousComponent k.val (gatePolynomial g (registerPolynomial p)) := by
  cases g with
  | constant c =>
    by_cases hk : k.val = 0 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_C σ c), hk]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_X F i), hk, statePolynomial]
  | add i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | sub i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | mul i j =>
    simp only [componentGate, poly_sumFin, map_sum, expressionPolynomial, map_mul, bind₁_X_right,
      statePolynomial, gatePolynomial, homogeneousComponent_product]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]

private theorem componentGate_cost {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    (componentGate g k).cost ≤ 2*(D+1)*g.cost := by
  cases g with
  | constant c => simp [componentGate, Expression.cost, Gate.cost]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, Expression.cost, Gate.cost, hk]
  | add i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | sub i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | mul i j =>
    simp [componentGate, LinearExpression.cost_sumFin, Expression.cost, Gate.cost]
    omega

private theorem componentStep_cost [Fintype σ] {r D : ℕ} (g : Gate F σ (Fin r)) :
    (Family.expressions (@componentStep F σ _ r D g)).cost ≤ 2*(D+1)^2*g.cost := by
  classical
  rw [Family.cost_expressions, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [componentStep, Expression.cost, Finset.sum_const_zero, zero_add, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, add_zero]
  rw [← Fin.sum_univ_succ (fun k : Fin (D+1) => (componentGate g k).cost)]
  calc
    _ ≤ ∑ _k : Fin (D+1), 2*(D+1)*g.cost := Finset.sum_le_sum fun k _ => componentGate_cost g k
    _ = 2*(D+1)^2*g.cost := by simp <;> ring

theorem exists_homogeneousComponent_program [Fintype σ] (D : ℕ) {r : ℕ}
    (p : Program F σ r) :
    ∃ (s : ℕ) (q : Program F σ s) (out : Fin r → Fin (D+1) → Fin s),
      (∀ i k, registerPolynomial q (out i k) =
        homogeneousComponent k.val (registerPolynomial p i)) ∧
      q.cost ≤ 2*(D+1)^2*p.cost := by
  classical
  suffices ∃ q : Family F σ (ComponentState σ r D),
      (∀ i, familyPolynomial q i = statePolynomial p i) ∧ q.cost ≤ 2*(D+1)^2*p.cost by
    obtain ⟨q, hq, hc⟩ := this
    exact ⟨q.registers, q.program, fun i k => q.output (.inr (i,k)),
      fun i k => hq (.inr (i,k)), hc⟩
  induction p with
  | nil =>
    let e : ComponentState σ 0 D → Expression F σ := Sum.elim Expression.input (fun j => j.1.elim0)
    refine ⟨Family.expressions e, ?_, ?_⟩
    · rintro (i|⟨i,k⟩)
      · exact familyPolynomial_expressions e (.inl i)
      · exact i.elim0
    · simp [Family.cost_expressions, e, Fintype.sum_sum_type, Expression.cost, Program.cost]
  | @step r p g ih =>
    obtain ⟨q, hq, hc⟩ := ih
    refine ⟨q.compose (Family.expressions (componentStep g)), ?_, ?_⟩
    · intro i
      rw [familyPolynomial_compose, familyPolynomial_expressions, funext hq]
      rcases i with i | ⟨i,k⟩
      · simp [componentStep, expressionPolynomial, statePolynomial]
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact componentGate_correct p g k
        · simp [componentStep, expressionPolynomial, statePolynomial]
    · rw [Family.cost_compose, Program.cost_step, Nat.mul_add]
      exact Nat.add_le_add hc (componentStep_cost g)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F σ τ : Type*} [Field F]

private theorem homogeneousComponent_expand (D : ℕ) [Fintype (DegreeMonomial σ D)]
    (f : MvPolynomial σ F) :
    homogeneousComponent D f = ∑ m : DegreeMonomial σ D, C (f.coeff m.val) * monomial m.val 1 := by
  classical
  ext1 v
  simp only [coeff_homogeneousComponent, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  by_cases hv : v.degree = D
  · let m : DegreeMonomial σ D := ⟨v, hv⟩
    rw [ite_eq_left_iff.mpr (by simp [hv]), Finset.sum_eq_single m]
    · simp [m]
    · intro j _ hj
      simp [show j.val ≠ v from fun he => hj (Subtype.ext he)]
    · simp
  · simp only [hv, reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro m _
    simp [show m.val ≠ v from fun he => hv (he ▸ m.property)]

private theorem eval_projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (f : MvPolynomial σ F) (t : DegreeMonomial τ d) :
    aeval (degreeCoefficientVector D f) (projectionCoordinates D d z t) =
      degreeCoefficientVector d (aeval z (homogeneousComponent D f)) t := by
  rw [homogeneousComponent_expand]
  simp [projectionCoordinates, degreeCoefficientVector, coeff_sum, coeff_C_mul, aeval_eq_bind₁]

private theorem closure_projection [Fintype σ] (D d s : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F)
    (hf : degreeCoefficientVector D f ∈ zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F σ D s))) :
    degreeCoefficientVector d (aeval (fun i => Sum.elim X C (p i)) (homogeneousComponent D f)) ∈
      zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F τ d (2*(D+1)^2*s))) := by
  classical
  let : Fintype (DegreeMonomial σ D) := (Finsupp.finite_of_degree_eq (σ := σ) D).fintype
  let z (i : σ) : MvPolynomial τ F := Sum.elim X C (p i)
  let a := projectionCoordinates D d z
  have ha (g : MvPolynomial σ F) :
      (fun t => aeval (degreeCoefficientVector D g) (a t)) =
        degreeCoefficientVector d (aeval z (homogeneousComponent D g)) :=
    funext (eval_projectionCoordinates D d z g)
  intro b hb
  change aeval (degreeCoefficientVector d (aeval z (homogeneousComponent D f))) b = 0
  rw [← ha, ← aeval_bind₁]
  apply hf
  rintro _ ⟨r, q, o, hcost, rfl⟩
  change aeval _ (bind₁ a b) = 0
  rw [aeval_bind₁, ha]
  apply hb
  obtain ⟨r', q', out, hout, hbound⟩ := exists_homogeneousComponent_program D q
  let k : Fin (D+1) := ⟨D, by omega⟩
  refine ⟨r', q'.mapSource p, out o k, ?_, ?_⟩
  · simpa only [Program.cost_mapSource] using hbound.trans (Nat.mul_le_mul_left _ hcost)
  · rw [registerPolynomial_mapSource, hout]

theorem degreeBorderSize_projection_le [Fintype σ] (D d : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F) (hf : f.IsHomogeneous D) :
    degreeBorderSize d (aeval (fun i => Sum.elim X C (p i)) f) ≤
      2*(D+1)^2*degreeBorderSize D f := by
  let K := AlgebraicClosure F
  let h : F →+* K := algebraMap F K
  let q (i : σ) : τ ⊕ K := (p i).map id h
  have hq (i : σ) :
      map h (Sum.elim X C (p i) : MvPolynomial τ F) = Sum.elim X C (q i) := by
    cases e : p i <;> simp [q, e]
  have hmap : homogeneousComponent D (map h f) = map h f := by
    ext1 m
    have hcoeff := congrArg (fun g : MvPolynomial σ F => h (g.coeff m)) (homogeneousComponent_eq_self hf)
    simpa only [coeff_homogeneousComponent, coeff_map, apply_ite h, map_zero] using hcoeff
  apply (degreeBorderSize_le_iff ..).mpr
  change degreeCoefficientVector d (map h (aeval _ f)) ∈ _
  rw [aeval_eq_bind₁, map_bind₁, funext hq, ← aeval_eq_bind₁, ← hmap]
  exact closure_projection D d _ q (map h f) ((degreeBorderSize_le_iff D _ f).mp le_rfl)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

variable [Nonempty I]

omit [Nonempty I] in

theorem mul_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X * U ≤ Y * V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact Raw.mul_restricts h g

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
section

open SiteTensor

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

theorem diagonal_pos {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ Y) :
    0 < P.price (Raw.diagonal I K (Fin 2)) x := by
  obtain ⟨i, j, hne⟩ := exists_pair_ne I
  exact (dist_pos.mpr (x.injective.ne hne)).trans_le (P.dist_le_diagonal x i j)

theorem normalized_group {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {J : Type} [Fintype J] [Nontrivial J] (y : J ↪ Y) :
    ∃ φ : normalizedSpectrum (fun a b : TensorClass.{0} J K => a ≤ b),
      0 < P.price (Raw.diagonal J K (Fin 2)) y ∧
      ∀ {I : Type} [Fintype I] (σ : I → J) (T : Raw.{0} I K), T.coeff ≠ 0 →
        P.price T (y ∘ σ) = P.price (Raw.diagonal J K (Fin 2)) y *
          Real.logb 2 (φ.val (ofRaw (T.group σ)) : ℝ) := by
  obtain ⟨φ, hφ⟩ := P.normalized y
  refine ⟨φ, P.diagonal_pos y, ?_⟩
  intro I _ σ T hT
  exact (P.group T σ y).trans (hφ _ ((T.group_ne_zero_iff σ).2 hT))

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast <;> ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast <;> ring

theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t] <;> ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t] <;> ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance instIsOrderedMonoidTensorClass [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction
section
open SiteTensor

variable {F : Type*} [Field F]

variable {ι : Type} [Fintype ι] [Nonempty ι]

private instance instNontrivialSumQ682EF_p0 {α β : Type*} [Nonempty α] [Nonempty β] :
    Nontrivial (α ⊕ β) :=
  ⟨⟨Sum.inl (Classical.arbitrary α), Sum.inr (Classical.arbitrary β), Sum.inl_ne_inr⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGrid

open scoped BigOperators Classical

variable {m n : ℕ} {R : Type*} [CommSemiring R]

private theorem constant_of_adjacent {k : ℕ} (x : Fin (k + 1) → Bool)
    (h : ∀ t : Fin k, x t.castSucc = x t.succ) (t : Fin (k + 1)) : x 0 = x t :=
  Fin.inductionOn t rfl fun j ih => ih.trans (h j)

theorem contraction_eq_generatingSum (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) :
    contraction E left right top bottom =
      generatingSum E (fun i b => left i b * right i b) (fun j b => top j b * bottom j b) := by
  classical
  unfold contraction generatingSum
  symm
  apply Fintype.sum_of_injective fill
  · exact Function.LeftInverse.injective (g := entrance) (fun _ => rfl)
  · intro w hw
    have hbad : ¬(∀ (i : Fin m) (j : Fin n),
        w.1 i j.castSucc = w.1 i j.succ ∧ w.2 j i.castSucc = w.2 j i.succ ∧
        (E i j → w.1 i j.castSucc = true → w.2 j i.castSucc ≠ true)) := by
      intro h
      apply hw
      refine ⟨entrance w, Prod.ext ?_ ?_⟩
      · funext i j
        exact constant_of_adjacent (w.1 i) (fun t => (h i t).1) j
      · funext j i
        exact constant_of_adjacent (w.2 j) (fun t => (h t j).2.1) i
    simp only [crossing, Fintype.prod_boole, Prod.forall, hbad, ite_false, if_false, mul_zero]
  · intro b
    simp only [crossing, fill, eq_self, true_and, Fintype.prod_boole, Prod.forall]
    unfold Independent
    split_ifs <;> simp

theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    contraction E (fun i b => MvPolynomial.X (Sum.inl i, b)) (fun _ _ => 1)
      (fun j b => MvPolynomial.X (Sum.inr j, b)) (fun _ _ => 1) =
      polynomial (R := R) E := by
  simp only [contraction_eq_generatingSum, mul_one, polynomial]

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGraph

open scoped Classical BigOperators
variable {V E σ τ R : Type*} [CommSemiring R]

theorem project_polynomial [Fintype V] (p : V × Bool → ProjectionAtom R τ) (left right : E → V) :
    project p (polynomial R left right) =
      weightedSum left right (fun v b => atomPolynomial (p (v,b))) := by
  unfold project polynomial
  simp only [map_sum, weightedSum, apply_ite, map_prod, MvPolynomial.aeval_X, map_zero]

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {O T E R : Type*} [Fintype O] [Fintype T] [CommRing R]

theorem marked_weightedSum (left right : E → O) (pos : O → T) (w : O → R) :
    weightedSum (markedLeft left) (markedRight right pos) (markedWeight w) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then w o else 1) else 0 := by
  let occ (x : O → Bool) (t : T) : Prop := ∃ o, pos o = t ∧ x o = true
  let v (x : O → Bool) (t : T) (y : Bool) : R :=
    if occ x t → y ≠ true then (if y then -1 else 1) else 0
  have hmark (x : O → Bool) : (∑ y : T → Bool, ∏ t, v x t (y t)) = if ∀ t, occ x t then 1 else 0 := by
    rw [← Fintype.prod_sum]
    have hf (t : T) : (∑ y, v x t y) = if occ x t then 1 else 0 := by
      by_cases ht : occ x t <;> simp [v, ht]
    simp only [hf]
    exact Fintype.prod_boole
  let eqv := (Equiv.sumArrowEquivProdArrow O T Bool).symm
  let F (b : O ⊕ T → Bool) := if independent (markedLeft left) (markedRight right pos) b then
    ∏ i, markedWeight w i (b i) else 0
  trans (∑ b, F b)
  · unfold weightedSum F
    congr 1
    ext b
    simp
  rw [← eqv.sum_comp F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hi (y : T → Bool) :
      independent (markedLeft left) (markedRight right pos) (eqv (x,y)) ↔
        independent left right x ∧ ∀ t, occ x t → y t ≠ true := by
    change (∀ e : E ⊕ O, _) ↔ _
    rw [Sum.forall]
    change (_ ∧ ∀ o, x o = true → y (pos o) ≠ true) ↔ _
    apply and_congr_right
    intro _
    exact ⟨fun h t ⟨o, he, hx⟩ => he ▸ h o hx, fun h o ho => h _ ⟨o,rfl,ho⟩⟩
  let W := ∏ o, (if x o then w o else 1)
  have hterm (y : T → Bool) :
      F (eqv (x,y)) = if independent left right x then W * ∏ t, v x t (y t) else 0 := by
    simp only [F, hi, Fintype.prod_sum_type, markedWeight, Sum.elim_inl, Sum.elim_inr,
      eqv, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    rw [show (∏ t, v x t (y t)) = if ∀ t, occ x t → y t ≠ true then
        ∏ t, (if y t then (-1:R) else 1) else 0 from Fintype.prod_ite_zero ..]
    split_ifs <;> simp_all [W]
    congr 1
  simp only [hterm]
  by_cases h : independent left right x
  · simp only [h, ite_true, if_true, true_and, ← Finset.mul_sum, hmark]
    by_cases hz : ∀ t, occ x t <;> simp [occ] at hz ⊢ <;> simp_all [occ, W]
  · simp [h]

theorem project_markedPolynomial {σ : Type*} (left right : E → O)
    (pos : O → T) (w : O → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (markedLeft left) (markedRight right pos)) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then atomPolynomial (w o) else 1) else 0 := by
  rw [project_polynomial]
  have hw : (fun (v : O ⊕ T) b => atomPolynomial (markedProjection w (v,b))) =
      markedWeight (fun o => atomPolynomial (w o)) := by
    funext v b
    cases v <;> cases b <;> simp [markedProjection, markedWeight, atomPolynomial]
  rw [hw, marked_weightedSum]

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.port_fst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped BigOperators Classical

variable {V R : Type*} {d : V → ℕ}

variable [CommRing R]

theorem signed_path (a b : Bool) :
    (∑ l : Bool, ∑ r : Bool, if pathCompatible a l r b then
      signWeight (R := R) l * signWeight r else 0) =
      if a = b then (if a then 1 else -1) else 0 := by
  cases a <;> cases b <;> simp [pathCompatible, signWeight]

private theorem contraction_at_copy [Fintype V] (c : Copies d → Bool) (v : R) :
    (∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    v * ∏ j : Links d, (if c (prev j) = c (nextCopy j) then
      (if c (prev j) then 1 else -1) else 0) := by
  let table (j : Links d) (a b : Bool) : R :=
    if pathCompatible (c (prev j)) a b (c (nextCopy j))
    then signWeight a * signWeight b else 0
  have factor (l r : Links d → Bool) :
      (if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
      v * ∏ j, table j (l j) (r j) := by
    by_cases h : ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j))
    · simp [table, h, Finset.prod_mul_distrib, mul_assoc]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [table, hj]), mul_zero]
  simp_rw [factor, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ l : Links d → Bool, ∏ j, ∑ b : Bool, table j (l j) b := by
      apply Finset.sum_congr rfl
      intro l _
      exact (Fintype.prod_sum (fun j b => table j (l j) b)).symm
    _ = ∏ j : Links d, ∑ a : Bool, ∑ b : Bool, table j a b :=
      (Fintype.prod_sum (fun j a => ∑ b : Bool, table j a b)).symm
    _ = _ := Finset.prod_congr rfl fun j _ => signed_path _ _

theorem contract_paths [Fintype V] (d : V → ℕ) (F : (Copies d → Bool) → R) :
    (∑ c : Copies d → Bool, ∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        F c * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    ∑ x : V → Bool, F (fun j => x j.1) := by
  simp_rw [contraction_at_copy]
  let fill (x : V → Bool) (j : Copies d) := x j.1
  symm
  apply Fintype.sum_of_injective fill
  · intro x y he
    funext v
    exact congrFun he ⟨v, 0⟩
  · intro c hc
    have hbad : ¬ ∀ j : Links d, c (prev j) = c (nextCopy j) := by
      intro hagree
      apply hc
      refine ⟨fun v => c ⟨v, 0⟩, ?_⟩
      funext ⟨v, i⟩
      exact Fin.inductionOn i rfl fun j ih => ih.trans (hagree ⟨v,j⟩)
    obtain ⟨j, hj⟩ := not_forall.mp hbad
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  · intro x
    simp only [fill, prev, nextCopy, ite_true, if_true]
    rw [Fintype.prod_sigma]
    have heven (v : V) : (∏ _i : Fin (2 * d v), if x v then (1 : R) else -1) = 1 := by
      cases hx : x v <;> simp [pow_mul]
    change _ = F (fun j => x j.1) * ∏ v : V, ∏ _i : Fin (2 * d v), if x v then (1 : R) else -1
    rw [Finset.prod_eq_one (fun i _ => heven i), mul_one]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetCubic

open scoped Classical BigOperators

variable {V E : Type*} {d : V → ℕ}

theorem prev_injective : Function.Injective (prev (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.castSuccEmb (n := 2 * d v))).injective

theorem nextCopy_injective : Function.Injective (nextCopy (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.succEmb (2 * d v))).injective

variable [Fintype E]

theorem sum_incidenceDegree [Fintype V] (l r : E → V) :
    ∑ v, incidenceDegree l r v = 2 * Fintype.card E := by
  simpa [Fintype.card_sigma, Fintype.card_sum, two_mul, incidenceDegree] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv (flagVertex l r))

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] (l r : E → V)

variable [Fintype V]

theorem degree_le_three (v : Vertex l r) :
    Fintype.card {e : Edge l r // left l r e = v ∨ right l r e = v} ≤ 3 := by
  let f (e : {e : Edge l r // left l r e = v ∨ right l r e = v}) := color l r e.1
  suffices hf : Function.Injective f by simpa using Fintype.card_le_of_injective f hf
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  change color l r a = color l r b at h
  rcases v with v | v | v <;> rcases a with a | a | a | a <;> rcases b with b | b | b | b <;>
    simp [color, left, right] at h ha hb ⊢
  all_goals first
    | exact prev_injective (ha.trans hb.symm)
    | exact nextCopy_injective (ha.trans hb.symm)
    | exact ha.trans hb.symm
    | rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simpa using (port l r).injective (ha.trans hb.symm)

private theorem card_links : Fintype.card (Links (incidenceDegree l r)) = 4 * Fintype.card E := by
  simp only [Links, Fintype.card_sigma, Fintype.card_fin, ← Finset.mul_sum, sum_incidenceDegree]
  omega

private theorem card_copies : Fintype.card (Copies (incidenceDegree l r)) =
    Fintype.card V + 4 * Fintype.card E := by
  simp only [Copies, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_incidenceDegree, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

theorem card_vertex : Fintype.card (Vertex l r) = Fintype.card V + 12 * Fintype.card E := by
  simp only [Vertex, Fintype.card_sum, card_copies, card_links]
  omega

theorem card_edge : Fintype.card (Edge l r) = 13 * Fintype.card E := by
  simp only [Edge, Fintype.card_sum, card_links]
  omega

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic

open scoped Classical BigOperators
open IndependentSetGraph (independent weightedSum)
variable {V E R : Type*} [Fintype V] [Fintype E] [CommRing R] (l r : E → V)

private theorem sum_split {A B M : Type*} [Fintype (A ⊕ B → Bool)]
    [Fintype (A → Bool)] [Fintype (B → Bool)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    (∑ z, f z) = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fintype V] in
private theorem independent_iff (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    independent (left l r) (right l r) (Sum.elim c (Sum.elim p q)) ↔
      (∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true) ∧
        ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) := by
  unfold independent pathCompatible
  simp only [Sum.forall, left, right, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, fun j => ⟨h₁ j, h₂ j, h₃ j⟩⟩
  · rintro ⟨h, hlinks⟩
    exact ⟨h, fun j => (hlinks j).1, fun j => (hlinks j).2.1, fun j => (hlinks j).2.2⟩

private theorem prod_weights (w : V → Bool → R) (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    (∏ v : Vertex l r, weights l r w v (Sum.elim c (Sum.elim p q) v)) =
      (∏ v, w v (c ⟨v, 0⟩)) * ((∏ j, signWeight (p j)) * ∏ j, signWeight (q j)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 2
  funext v
  rw [Fin.prod_univ_succ]
  simp [weights]

theorem weightedSum_eq (w : V → Bool → R) :
    weightedSum (left l r) (right l r) (weights l r w) = weightedSum l r w := by
  let d := incidenceDegree l r
  let F (c : Copies d → Bool) : R :=
    if ∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true
    then ∏ v, w v (c ⟨v, 0⟩) else 0
  let : DecidableEq (Vertex l r) := fun a b => Classical.propDecidable (a = b)
  unfold weightedSum
  let g (b : Vertex l r → Bool) := if independent (left l r) (right l r) b then
    ∏ v, weights l r w v (b v) else 0
  calc
    _ = ∑ c : Copies d → Bool, ∑ a : Links d ⊕ Links d → Bool, g (Sum.elim c a) :=
      @sum_split (Copies d) (Links d ⊕ Links d) R _ _ _ _ g
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
      g (Sum.elim c (Sum.elim p q)) :=
      Finset.sum_congr rfl fun c _ =>
        @sum_split (Links d) (Links d) R _ _ _ _ (fun a => g (Sum.elim c a))
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
          if ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) then
            F c * (∏ j, signWeight (p j)) * ∏ j, signWeight (q j) else 0 := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
      simp only [g, independent_iff, prod_weights, F]
      split_ifs <;> simp_all [mul_assoc]
      dsimp [d] at *
    _ = ∑ x : V → Bool, F (fun j => x j.1) := contract_paths d F
    _ = _ := by simp [F, independent, flagVertex]

theorem project_polynomial :
    IndependentSetGraph.project (projection (R := R) l r)
        (IndependentSetGraph.polynomial R (left l r) (right l r)) =
      IndependentSetGraph.polynomial R l r := by
  rw [IndependentSetGraph.project_polynomial]
  unfold IndependentSetGraph.polynomial
  convert weightedSum_eq l r (fun v b => (MvPolynomial.X (v, b) : MvPolynomial (V × Bool) R)) using 2
  all_goals try with_reducible_and_instances rfl
  funext v b
  rcases v with ⟨v, i⟩ | j
  · by_cases h : i = 0 <;> simp [projection, weights, IndependentSetGraph.atomPolynomial, h]
  · cases b <;> simp [projection, weights, signWeight, IndependentSetGraph.atomPolynomial]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph

open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommRing R]

private theorem sum_edgeTerm (a b : Bool) :
    (∑ c, edgeTerm (R := R) a b c) = if a || b then 1 else 0 := by
  cases a <;> cases b <;> simp [edgeTerm]

private theorem incidenceTerm (l r : Fin n → Fin m) (a : Fin m → Bool) (c : Fin n → Bool) :
    (if IndependentSetGrid.Independent (incidence l r) (a,c) then
      ∏ j, (if c j then (-1:R) else 1) else 0) = ∏ e, edgeTerm (a (l e)) (a (r e)) (c e) := by
  have term (j) : edgeTerm (a (l j)) (a (r j)) (c j) =
      (if c j then (-1:R) else 1) *
        (if c j = true → a (l j) = false ∧ a (r j) = false then 1 else 0) := by
    cases ha : a (l j) <;> cases hb : a (r j) <;> cases hc : c j <;> simp_all [edgeTerm]
  simp_rw [term, Finset.prod_mul_distrib, Fintype.prod_boole]
  have iffcond : IndependentSetGrid.Independent (incidence l r) (a,c) ↔
      ∀ i, c i = true → a (l i) = false ∧ a (r i) = false := by
    constructor
    · intro h e he
      constructor
      · cases ha : a (l e)
        · rfl
        · exact False.elim (h _ _ (Or.inl rfl) ha he)
      · cases ha : a (r e)
        · rfl
        · exact False.elim (h _ _ (Or.inr rfl) ha he)
    · intro h i e hi ha he
      rcases hi with hli | hri
      · exact Bool.noConfusion ((hli ▸ (h e he).1).symm.trans ha)
      · exact Bool.noConfusion ((hri ▸ (h e he).2).symm.trans ha)
  rw [iffcond]
  split <;> simp

theorem generatingSum_incidence (l r : Fin n → Fin m) (w : Fin m → Bool → R) :
    IndependentSetGrid.generatingSum (incidence l r) (fun i b => w i (!b))
      (fun _ b => if b then -1 else 1) = weightedSum l r w := by
  classical
  unfold IndependentSetGrid.generatingSum weightedSum
  rw [Fintype.sum_prod_type]
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have heq : (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    Subsingleton.elim _ _
  rw [heq]
  apply Fintype.sum_equiv e
  intro a
  let W := ∏ i, w i (!(a i))
  have row (c : Fin n → Bool) :
      (if IndependentSetGrid.Independent (incidence l r) (a,c) then
        W * ∏ j, (if c j then (-1:R) else 1) else 0) =
        W * ∏ i, edgeTerm (a (l i)) (a (r i)) (c i) := by
    rw [← incidenceTerm l r]
    split <;> simp
  change (∑ c : Fin n → Bool, if IndependentSetGrid.Independent (incidence l r) (a,c) then
    W * ∏ j, (if c j then (-1:R) else 1) else 0) = _
  simp_rw [row, ← Finset.mul_sum, ← Fintype.prod_sum, sum_edgeTerm, Fintype.prod_boole]
  have hgood : (∀ i, (a (l i) || a (r i)) = true) ↔ independent l r (e a) := by
    simp only [independent]
    change _ ↔ ∀ i, (!a (l i)) = true → (!a (r i)) ≠ true
    constructor
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
  by_cases hh : independent l r (e a)
  · simp [hgood.mpr hh, hh, W, e]
  · have hbad := fun hc => hh (hgood.mp hc)
    simp only [if_neg hbad, mul_zero, if_neg hh]

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem weightedSum_endpoint (l r : E → V) (w : V → Bool → R) :
    weightedSum (endpoint l) (endpoint r) (fun i => w ((Fintype.equivFin V).symm i)) =
      weightedSum l r w := by
  classical
  let e := Fintype.equivFin V
  let a : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) :=
    e.symm.arrowCongr (Equiv.refl Bool)
  unfold weightedSum
  have hfin : (fun i j : Fin (Fintype.card V) => Classical.propDecidable (i = j)) =
      instDecidableEqFin (Fintype.card V) := Subsingleton.elim _ _
  rw [hfin]
  apply Fintype.sum_equiv a
  intro x
  have hc : independent (endpoint l) (endpoint r) x ↔ independent l r (a x) := by
    change (∀ j, x (e (l ((Fintype.equivFin E).symm j))) = true →
      x (e (r ((Fintype.equivFin E).symm j))) ≠ true) ↔
      (∀ j, x (e (l j)) = true → x (e (r j)) ≠ true)
    constructor
    · intro h j
      simpa using h (Fintype.equivFin E j)
    · intro h j
      exact h ((Fintype.equivFin E).symm j)
  rw [hc]
  split
  · apply Fintype.prod_equiv e.symm
    intro i
    change w (e.symm i) (x i) = w (e.symm i) (x (e (e.symm i)))
    rw [e.apply_symm_apply]
  · rfl

theorem project_numbered_polynomial (l r : E → V) :
    project (numberedProjection (R := R) (V := V) (E := E))
      (IndependentSetGrid.polynomial (numberedIncidence l r)) = polynomial R l r := by
  classical
  have map_eq : ∀ (p : (Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool →
      ProjectionAtom R (V × Bool)), project p (IndependentSetGrid.polynomial (numberedIncidence l r)) =
      IndependentSetGrid.generatingSum (numberedIncidence l r)
        (fun i b => atomPolynomial (p (.inl i,b))) (fun j b => atomPolynomial (p (.inr j,b))) := by
    intros
    simp [project, IndependentSetGrid.polynomial, IndependentSetGrid.generatingSum,
      map_sum, apply_ite, map_prod]
  rw [map_eq]
  convert (generatingSum_incidence (endpoint l) (endpoint r)
    (fun i b => MvPolynomial.X ((Fintype.equivFin V).symm i,b) :
      Fin (Fintype.card V) → Bool → MvPolynomial (V × Bool) R)).trans
    (weightedSum_endpoint l r (fun i b => MvPolynomial.X (i,b))) using 1
  · apply congrArg
    funext j b
    cases b <;> simp [numberedProjection, atomPolynomial]
  · rfl

theorem row_degree_le (l r : E → V) (D : ℕ)
    (hdegree : ∀ v, Fintype.card {e // l e = v ∨ r e = v} ≤ D) (i : Fin (Fintype.card V)) :
    Fintype.card {j // numberedIncidence l r i j} ≤ D := by
  let f : {j // numberedIncidence l r i j} →
      {e // l e = (Fintype.equivFin V).symm i ∨ r e = (Fintype.equivFin V).symm i} :=
    fun j => ⟨(Fintype.equivFin E).symm j, j.property.imp
      (fun h => (Fintype.equivFin V).eq_symm_apply.mpr h)
      (fun h => (Fintype.equivFin V).eq_symm_apply.mpr h)⟩
  exact (Fintype.card_le_of_injective f (fun _ _ h =>
    Subtype.ext ((Fintype.equivFin E).symm.injective (congrArg Subtype.val h)))).trans (hdegree _)

theorem column_degree_le (l r : E → V) (j : Fin (Fintype.card E)) :
    Fintype.card {i // numberedIncidence l r i j} ≤ 2 := by
  classical
  let f (i : {i // numberedIncidence l r i j}) : Bool := decide (endpoint l j = i.1)
  have hinj : Function.Injective f := by
    intro a b h
    change decide (endpoint l j = a.1) = decide (endpoint l j = b.1) at h
    have he : endpoint l j = a.1 ↔ endpoint l j = b.1 := by simpa using h
    have ha := a.property
    have hb := b.property
    change endpoint l j = a.1 ∨ endpoint r j = a.1 at ha
    change endpoint l j = b.1 ∨ endpoint r j = b.1 at hb
    apply Subtype.ext
    by_cases hla : endpoint l j = a.1
    · exact hla.symm.trans (he.mp hla)
    · exact (ha.resolve_left hla).symm.trans (hb.resolve_left (hla ∘ he.mpr))
  simpa using Fintype.card_le_of_injective f hinj

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

namespace IndependentSetGrid

open IndependentSetGraph
open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

theorem independent_padded_iff (E : Fin m → Fin n → Prop) (t : ℕ) (b : Bits (m+t) n) :
    Independent (padded E t) b ↔ Independent E (b.1 ∘ Fin.castAdd t, b.2) := by
  constructor
  · intro h i j hij
    exact h (i.castAdd t) j (by simpa [padded] using hij)
  · intro h i
    induction i using Fin.addCases with
    | left i => simpa [padded] using h i
    | right i => simp [padded]

theorem generatingSum_padded (E : Fin m → Fin n → Prop) (t : ℕ)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) :
    generatingSum (padded E t) (Fin.append row (fun _ b => if b then 0 else 1)) col =
      generatingSum E row col := by
  classical
  symm
  unfold generatingSum
  apply Fintype.sum_of_injective (extendBits t)
  · intro b b' h
    apply Prod.ext
    · funext i
      simpa [extendBits] using congrArg (fun z : Bits (m+t) n => z.1 (i.castAdd t)) h
    · exact congrArg (fun z : Bits (m+t) n => z.2) h
  · intro b hb
    have hbad : ∃ i : Fin t, b.1 (i.natAdd m) = true := by
      by_contra! h
      apply hb
      refine ⟨(b.1 ∘ Fin.castAdd t, b.2), Prod.ext ?_ rfl⟩
      funext i
      induction i using Fin.addCases with
      | left i => simp [extendBits]
      | right i => simpa [extendBits] using (Bool.eq_false_iff.mpr (h i)).symm
    obtain ⟨i, hi⟩ := hbad
    have hprod : (∏ j : Fin (m+t), (Fin.append row (fun _ b => if b then 0 else 1)) j (b.1 j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (i.natAdd m))
      simp [hi]
    simp [hprod]
  · intro b
    rw [independent_padded_iff, Fin.prod_univ_add]
    have hr : (extendBits t b).1 ∘ Fin.castAdd t = b.1 := by ext i; simp [extendBits]
    rw [hr]
    simp [extendBits]

theorem project_padded_polynomial (E : Fin m → Fin n → Prop) (t : ℕ) :
    project (paddingProjection (R := R) m n t) (polynomial (padded E t)) = polynomial E := by
  classical
  unfold project polynomial
  simp only [generatingSum, map_sum, apply_ite, map_prod, map_mul, map_zero, MvPolynomial.aeval_X]
  convert! generatingSum_padded E t (fun i b => MvPolynomial.X (R := R) (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b)) using 1
  all_goals try with_reducible_and_instances rfl
  unfold generatingSum
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  induction i using Fin.addCases with
  | left i => simp [paddingProjection, atomPolynomial]
  | right i => cases b.1 (i.natAdd m) <;> simp [paddingProjection, atomPolynomial]

theorem polynomial_isHomogeneous (E : Fin m → Fin n → Prop) :
    (polynomial (R := R) E).IsHomogeneous (m+n) := by
  unfold polynomial generatingSum
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  split
  · apply MvPolynomial.IsHomogeneous.mul
    · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : Fin m => 1)
        (fun i _ => MvPolynomial.isHomogeneous_X (R := R) (Sum.inl i, b.1 i))
    · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : Fin n => 1)
        (fun j _ => MvPolynomial.isHomogeneous_X (R := R) (Sum.inr j, b.2 j))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

end IndependentSetGrid
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped Classical

private theorem padded_row_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ i, Fintype.card {j // G i j} ≤ 3) (i : Fin (m+t)) :
    Fintype.card {j // IndependentSetGrid.padded G t i j} ≤ 3 := by
  induction i using Fin.addCases with
  | left i => simpa [IndependentSetGrid.padded] using h i
  | right i => simp [IndependentSetGrid.padded]

private theorem padded_column_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ j, Fintype.card {i // G i j} ≤ 3) (j : Fin k) :
    Fintype.card {i // IndependentSetGrid.padded G t i j} ≤ 3 := by
  let f : {i // G i j} → {i // IndependentSetGrid.padded G t i j} :=
    fun i => ⟨i.val.castAdd t, by simpa [IndependentSetGrid.padded] using i.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact ⟨⟨i, by simpa [IndependentSetGrid.padded] using hi⟩, rfl⟩
    | right i => simp [IndependentSetGrid.padded] at hi
  exact (Fintype.card_le_of_surjective f hf).trans (h j)

theorem exists_gridProjection_of_polynomial {R V E : Type*} [CommRing R] [Fintype V] [Fintype E]
    (l r : E → V) {N : ℕ} (hN : Fintype.card V + 25 * Fintype.card E ≤ N) :
    Nonempty (GridProjection R (V × Bool) (polynomial R l r) N) := by
  let a := Fintype.card (IndependentSetCubic.Vertex l r)
  let b := Fintype.card (IndependentSetCubic.Edge l r)
  let t := N - (a + b)
  let G := numberedIncidence (IndependentSetCubic.left l r) (IndependentSetCubic.right l r)
  have hab : a + b = Fintype.card V + 25 * Fintype.card E := by
    dsimp only [a, b]
    rw [IndependentSetCubic.card_vertex, IndependentSetCubic.card_edge]
    omega
  let p := IndependentSetGrid.paddingProjection (R := R) a b t
  let q := numberedProjection (R := R) (V := IndependentSetCubic.Vertex l r)
    (E := IndependentSetCubic.Edge l r)
  let s := IndependentSetCubic.projection (R := R) l r
  refine ⟨{ m := a + t, k := b, size_eq := by dsimp [t]; omega
            edge := IndependentSetGrid.padded G t
            row_degree := padded_row_degree G t
              (row_degree_le _ _ 3 (fun v => by
                simpa only [← Nat.card_eq_fintype_card] using IndependentSetCubic.degree_le_three l r v))
            col_degree := padded_column_degree G t fun j => (column_degree_le _ _ j).trans (by decide)
            pin := fun i => ((p i).elim q Sum.inr).elim s Sum.inr
            identity := ?_ }⟩
  rw [← project_comp, ← project_comp]
  rw [show project p (IndependentSetGrid.polynomial (IndependentSetGrid.padded G t)) =
      IndependentSetGrid.polynomial G from IndependentSetGrid.project_padded_polynomial G t]
  rw [show project q (IndependentSetGrid.polynomial G) = _ from project_numbered_polynomial _ _]
  exact IndependentSetCubic.project_polynomial l r

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

namespace TourOption

variable {m : ℕ}

theorem conflict_symm {a b : TourOption m} (hc : conflict a b) : conflict b a := by
  unfold conflict at *
  grind

theorem code_injective : Function.Injective (code : TourOption m → _) := by
  intro a b h
  have he := finProdFinEquiv.injective h
  have hsd := finProdFinEquiv.injective (Prod.mk.inj he).2
  exact TourOption.ext (Prod.mk.inj he).1 (Prod.mk.inj hsd).1 (Prod.mk.inj hsd).2

theorem independent_iff (x : TourOption m → Bool) :
    independent left right x ↔
      ∀ a b, x a = true → x b = true → ¬ conflict a b := by
  constructor
  · intro hi a b ha hb hc
    have hne := code_injective.ne hc.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi ⟨(a,b), h, hc⟩ ha hb
    · exact hi ⟨(b,a), h, conflict_symm hc⟩ hb ha
  · intro h e ha hb
    exact h _ _ ha hb e.property.2

end TourOption

variable {m : ℕ} [NeZero m]

open TourOption

private theorem bits_on_iff (π : RootedTour m) (a : TourOption m) :
    tourBits π a = true ↔ src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)) := by
  simp [tourBits]

private theorem bits_at (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    tourBits π (tourArc hm π t) = true := (bits_on_iff ..).2 ⟨rfl, rfl⟩

private theorem bits_injective (hm : 2 ≤ m) :
    Function.Injective (tourBits : RootedTour m → TourOption m → Bool) := by
  intro π ρ h
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hbit := bits_at hm π t
  rw [h] at hbit
  exact ((bits_on_iff ..).1 hbit).1

private theorem bits_valid (hm : 2 ≤ m) (π : RootedTour m) :
    independent left right (tourBits π) ∧ coveringOptions (tourBits π) := by
  refine ⟨(independent_iff _).2 ?_, fun t => ⟨tourArc hm π t, rfl, bits_at hm π t⟩⟩
  intro a b ha hb hconf
  obtain ⟨has,had⟩ := (bits_on_iff ..).1 ha
  obtain ⟨hbs,hbd⟩ := (bits_on_iff ..).1 hb
  have heq (hp : pos a = pos b) : a = b := TourOption.ext hp (by rw [has,hbs,hp]) (by rw [had,hbd,hp])
  obtain ⟨hne, hc | hc | ⟨hp, he⟩ | ⟨hp, he⟩⟩ := hconf
  · exact hne (heq hc)
  · exact hne (heq (π.val.injective (has.symm.trans (hc.trans hbs))))
  · exact he (by rw [had,hbs,hp])
  · exact he (by rw [hbd,has,hp])

private theorem bits_surject_onto_valid (hm : 2 ≤ m) (x : TourOption m → Bool)
    (hi : independent left right x) (hc : coveringOptions x) :
    ∃ π : RootedTour m, tourBits π = x := by
  choose s hs hsx using hc
  have hconf := (independent_iff x).1 hi
  have huniq {t : Fin m} {a : TourOption m} (ht : pos a = t) (ha : x a = true) : a = s t := by
    by_contra hne
    exact hconf a (s t) ha (hsx t) ⟨hne, Or.inl (ht.trans (hs t).symm)⟩
  have hinj : Function.Injective (fun t => src (s t)) := by
    intro t u h
    by_contra hne
    have hsu : s t ≠ s u := fun he => hne ((hs t).symm.trans ((congrArg pos he).trans (hs u)))
    exact hconf (s t) (s u) (hsx t) (hsx u) ⟨hsu, Or.inr (Or.inl h)⟩
  let π := Equiv.ofBijective (fun t => src (s t)) ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hroot : π 0 = 0 := Fin.ext ((s 0).property.2 (by rw [show (s 0).val.1 = 0 from hs 0]; rfl))
  have hhead (t : Fin m) : dst (s t) = src (s (finRotate m t)) := by
    by_contra hbad
    have hne : s t ≠ s (finRotate m t) := fun he =>
      next_ne hm t ((hs _).symm.trans ((congrArg pos he.symm).trans (hs t)))
    exact hconf _ _ (hsx t) (hsx _) ⟨hne, Or.inr (Or.inr (Or.inl ⟨by rw [hs,hs],hbad⟩))⟩
  refine ⟨⟨π,hroot⟩, ?_⟩
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [bits_on_iff]
  constructor
  · rintro ⟨hs',hd'⟩
    have he := TourOption.ext (hs (pos a)).symm hs' (hd'.trans (hhead _).symm)
    exact he ▸ hsx (pos a)
  · intro ha
    have he := huniq (t := pos a) rfl ha
    exact ⟨congrArg src he, (congrArg dst he).trans (hhead _)⟩

private theorem bits_weight {R : Type*} [CommMonoid R] (hm : 2 ≤ m) (π : RootedTour m)
    (w : Fin m → Fin m → R) :
    (∏ a : TourOption m, if tourBits π a then w (src a) (dst a) else 1) =
      ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.prod_of_injective (tourArc hm π)
  · exact fun _ _ he => congrArg pos he
  · intro a ha
    have hbits : tourBits π a ≠ true := by
      intro h
      obtain ⟨hs,hd⟩ := (bits_on_iff ..).1 h
      exact ha ⟨pos a, TourOption.ext rfl hs.symm hd.symm⟩
    simp [hbits]
  · intro t
    rw [bits_at hm π t]
    rfl

theorem sum_coveringOptions {R : Type*} [CommSemiring R] (hm : 2 ≤ m) (w : Fin m → Fin m → R) :
    (∑ x : TourOption m → Bool, if independent left right x ∧ coveringOptions x then
      ∏ a, (if x a then w (src a) (dst a) else 1) else 0) =
      ∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.sum_of_injective tourBits (bits_injective hm)
  · intro x hx
    split_ifs with h
    · exact (hx (bits_surject_onto_valid hm x h.1 h.2)).elim
    · rfl
  · intro π
    rw [ite_eq_left (bits_valid hm π), bits_weight hm]

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {m : ℕ} [NeZero m]

private theorem rotate_pow_zero (t : Fin m) : (finRotate m ^ t.val) 0 = t := by
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate]
  simp [finCycle]

private theorem successorPerm_apply (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    (successorPerm hm π).val (π.val t) = π.val (finRotate m t) := by
  change (π.val * finRotate m * π.val⁻¹) (π.val t) = _
  simp [Equiv.Perm.mul_apply]

private theorem successorPerm_injective (hm : 2 ≤ m) : Function.Injective (successorPerm hm) := by
  intro π ρ he
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hav (τ : RootedTour m) : ((successorPerm hm τ).val ^ t.val) 0 = τ.val t := by
    change ((τ.val * finRotate m * τ.val⁻¹) ^ t.val) 0 = _
    have hzero : τ.val⁻¹ 0 = 0 := τ.val.injective (by simp [τ.property])
    rw [conj_pow, Equiv.Perm.mul_apply, hzero, Equiv.Perm.mul_apply, rotate_pow_zero]
  rw [← hav π, he, hav]

private theorem successorPerm_surjective (hm : 2 ≤ m) : Function.Surjective (successorPerm hm) := by
  intro p
  let orbit (t : Fin m) := (p.val ^ t.val) 0
  have hf : p.val.IsCycleOn (Finset.univ : Finset (Fin m)) := by simpa using p.property
  have hsur : Function.Surjective orbit := by
    intro a
    obtain ⟨n, hn, ha⟩ := hf.exists_pow_eq (Finset.mem_univ 0) (Finset.mem_univ a)
    exact ⟨⟨n, by simpa using hn⟩, ha⟩
  let e := Equiv.ofBijective orbit ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
  let π : RootedTour m := ⟨e, by change (p.val ^ (0 : Fin m).val) 0 = 0; simp⟩
  refine ⟨π, Subtype.ext (Equiv.ext fun a => ?_)⟩
  obtain ⟨t, rfl⟩ := π.val.surjective a
  rw [successorPerm_apply]
  change (p.val ^ (finRotate m t).val) 0 = p.val ((p.val ^ t.val) 0)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (hf.pow_apply_eq_pow_apply (Finset.mem_univ 0)).mpr
  simpa [finRotate_apply, Fin.val_add, Fin.val_one, Nat.add_mod_mod] using Nat.mod_modEq (t.val + 1) m

theorem rootedTour_sum_eq_cycles {R : Type*} [CommMonoid R] [AddCommMonoid R] (hm : 2 ≤ m)
    (w : Fin m → Fin m → R) :
    (∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t))) =
      ∑ p : HamiltonianPerm m, ∏ i, w i (p.val i) := by
  let e := Equiv.ofBijective (successorPerm hm) ⟨successorPerm_injective hm, successorPerm_surjective hm⟩
  rw [← e.sum_comp (fun p => ∏ i, w i (p.val i))]
  apply Finset.sum_congr rfl
  intro π _
  rw [← Equiv.prod_comp π.val (fun i => w i ((e π).val i))]
  apply Finset.prod_congr rfl
  intro t _
  exact congrArg (w (π.val t)) (successorPerm_apply hm π t).symm

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

theorem tour_projection (R : Type*) [CommRing R] {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    project (tourProjection R m) (polynomial R (tourLeft m) (tourRight m)) =
      hamiltonianCyclePolynomial R m := by
  rw [tourProjection, tourLeft, tourRight, project_markedPolynomial]
  refine Eq.trans ?_ ((sum_coveringOptions hm (fun a b => MvPolynomial.X (R := R) (a,b))).trans
    (rootedTour_sum_eq_cycles hm (fun a b => MvPolynomial.X (R := R) (a,b))))
  congr 1
  · ext x
    simp
  · funext x
    by_cases h : independent TourOption.left TourOption.right x ∧ coveringOptions x <;>
      simp_all [coveringOptions, atomPolynomial]

theorem tour_option_card_le (m : ℕ) : Fintype.card (TourOption m) ≤ m^3 := by
  have h := Fintype.card_le_of_injective (Subtype.val : TourOption m → _) Subtype.val_injective
  simpa [Fintype.card_prod, pow_succ, Nat.mul_assoc] using h

theorem tour_vertex_card_le (m : ℕ) : Fintype.card (TourVertex m) ≤ m^3 + m := by
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_right (tour_option_card_le m) _

theorem tour_edge_card_le (m : ℕ) : Fintype.card (TourEdge m) ≤ m^6 + m^3 := by
  have he := Fintype.card_le_of_injective (Subtype.val : TourOption.Edge m → _) Subtype.val_injective
  rw [Fintype.card_prod] at he
  rw [Fintype.card_sum]
  have h := tour_option_card_le m
  apply Nat.add_le_add _ h
  exact he.trans ((Nat.mul_le_mul h h).trans_eq (by ring))

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph
open scoped Classical BigOperators
noncomputable section

theorem exists_gridProjection_of_hamiltonian (R : Type*) [CommRing R] {m N : ℕ}
    (hm : 2 ≤ m) (hN : m^3 + m + 25 * (m^6 + m^3) ≤ N) :
    Nonempty (GridProjection R (Fin m × Fin m) (hamiltonianCyclePolynomial R m) N) := by
  let : NeZero m := ⟨by omega⟩
  have hsize : Fintype.card (TourVertex m) + 25 * Fintype.card (TourEdge m) ≤ N :=
    (Nat.add_le_add (tour_vertex_card_le m) (Nat.mul_le_mul_left 25 (tour_edge_card_le m))).trans hN
  obtain ⟨G⟩ := exists_gridProjection_of_polynomial (R := R) (tourLeft m) (tourRight m) hsize
  rw [← tour_projection R hm]
  exact ⟨G.project (tourProjection R m)⟩

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

theorem paddingIndex_tendsto {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    Tendsto (paddingIndex (A := A) (b := b)) atTop atTop := by
  unfold paddingIndex
  apply tendsto_nat_floor_atTop.comp
  exact (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hA)

theorem paddingIndex_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (N : ℕ) :
    A * (paddingIndex (A := A) (b := b) N : ℝ) ^ b ≤ N := by
  unfold paddingIndex
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  have hp := Real.rpow_le_rpow (by positivity) (Nat.floor_le (Real.rpow_nonneg hbase (1 / b))) hb.le
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hb.ne', Real.rpow_one] at hp
  exact (le_div_iff₀ hA).mp hp |>.trans_eq' (mul_comm _ _)

private theorem floor_scale_growth {A b ε ε' : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hε : 0 < ε) (hgap : ε' < ε / b) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ε' ≤ (⌊((N : ℝ) / A) ^ (1 / b)⌋₊ : ℝ) ^ ε := by
  let K := A ^ (ε / b) * (2 : ℝ) ^ ε
  have hK : 0 < K := by dsimp [K] <;> positivity
  have hg : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (ε / b - ε')) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun N : ℕ ↦ ((N : ℝ) / A) ^ (1 / b)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hA)
  filter_upwards [hg.eventually_ge_atTop (c * K), hx.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hlarge hxlarge hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  change c * K ≤ (N : ℝ) ^ (ε / b - ε') at hlarge
  rw [Real.rpow_sub hpos] at hlarge
  have hmain := (le_div_iff₀ (Real.rpow_pos_of_pos hpos ε')).mp hlarge
  calc
    c * (N : ℝ) ^ ε' ≤ (N : ℝ) ^ (ε / b) / K := by
      apply (le_div_iff₀ hK).mpr
      simpa [mul_right_comm] using hmain
    _ = (((N : ℝ) / A) ^ (1 / b) / 2) ^ ε := by
      rw [Real.div_rpow (Real.rpow_nonneg hbase _) (by norm_num), ← Real.rpow_mul hbase,
        show (1 / b) * ε = ε / b by ring, Real.div_rpow hpos.le hA.le]
      exact (div_div _ _ _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      have hf := Nat.sub_one_lt_floor (((N : ℝ) / A) ^ (1 / b))
      change 2 ≤ ((N : ℝ) / A) ^ (1 / b) at hxlarge
      linarith

private theorem eventually_poly_overhead_le {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) + 1) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
  have hT := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_rpow_exp_pos_mul_atTop (2 / r) (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hT
  have hbound := hsmall.bound (show 0 < (4 * C)⁻¹ by positivity)
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow : ((N : ℝ) ^ r) ^ (2 / r) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hr.ne', Real.rpow_two]
  change ‖((N : ℝ) ^ r) ^ (2 / r)‖ ≤ (4 * C)⁻¹ * ‖Real.exp (Real.log 2 * (N : ℝ) ^ r)‖ at hN
  rw [hpow, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hN
  have hmul : 4 * C * (N : ℝ) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
    calc
      _ ≤ (4 * C) * ((4 * C)⁻¹ * 2 ^ ((N : ℝ) ^ r)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by field_simp
  calc
    C * ((N : ℝ) + 1) ^ 2 ≤ C * ((N : ℝ) + N) ^ 2 := by gcongr
    _ = 4 * C * (N : ℝ) ^ 2 := by ring
    _ ≤ _ := hmul

private theorem eventually_le_of_projected_bound {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {e s : ℕ → ℝ} (hlarge : ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ^ r ≤ e N)
    (hproj : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (e N) ≤ C * ((N : ℝ) + 1) ^ 2 * (1 + s N)) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ r) ≤ s N := by
  filter_upwards [eventually_poly_overhead_le hC hr, hlarge, hproj, eventually_ge_atTop 1] with
    N hpoly hlarge hproj hN1
  let a : ℝ := (N : ℝ) ^ r
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hN1) hr.le
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h2a : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha'.le
  have hcost : 0 < C * ((N : ℝ) + 1) ^ 2 := by positivity
  by_contra! hsmall
  have hlt : (2 : ℝ) ^ (e N) < 2 ^ (3 * a) := calc
    _ ≤ _ := hproj
    _ < C * ((N : ℝ) + 1) ^ 2 * (1 + 2 ^ a) := by gcongr
    _ ≤ 2 ^ a * (1 + 2 ^ a) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ 2 ^ a * ((2 : ℝ) * 2 ^ a) := by gcongr; linarith
    _ = (2 : ℝ) ^ (a + 1 + a) := by rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hle : (2 : ℝ) ^ (3 * a) ≤ 2 ^ (e N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change 4 * a ≤ e N at hlarge; linarith)
  exact (not_lt_of_ge hle) hlt

theorem borderSize_lower_of_indexed_padding {source target : ℕ → ℕ} {A b C ε ε' : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hC : 0 < C) (hε : 0 < ε)
    (hε' : 0 < ε') (hgap : ε' < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ source n)
    (hprojection : ∀ᶠ N : ℕ in atTop, (source (paddingIndex (A := A) (b := b) N) : ℝ) ≤
      C * ((N : ℝ) + 1) ^ 2 * (1 + (target N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ ε') ≤ target N := by
  apply eventually_le_of_projected_bound hC hε' (floor_scale_growth hA hb hε hgap 4)
  filter_upwards [(paddingIndex_tendsto hA hb).eventually hlower, hprojection] with N hN hp
  exact hN.trans hp

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section
open Filter
open scoped Classical

namespace IndependentSetGraph

theorem GridProjection.borderSize_le {F σ : Type*} [Field F] {N : ℕ} {f : MvPolynomial σ F}
    (G : GridProjection F σ f N) (d : ℕ) :
    degreeBorderSize d f ≤ 2*(N+1)^2*degreeBorderSize N (IndependentSetGrid.polynomial (R := F) G.edge) := by
  have hh := IndependentSetGrid.polynomial_isHomogeneous (R := F) G.edge
  rw [G.size_eq] at hh
  have h := degreeBorderSize_projection_le N d G.pin _ hh
  change degreeBorderSize d (IndependentSetGraph.project G.pin _) ≤ _ at h
  simpa only [G.identity] using h

theorem hardSubcubicGrids_of_polynomial_projections {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (projected : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection F (σ n) (f n) N))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε)) (f n)) :
    HardSubcubicGrids F δ := by
  classical
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  let n := paddingIndex (A := (A:ℝ)) (b := (b:ℝ))
  let good (N : ℕ) := Nonempty (GridProjection F (σ (n N)) (f (n N)) N)
  have eventually_good : ∀ᶠ N : ℕ in atTop, good N := by
    filter_upwards [(paddingIndex_tendsto hAr hbr).eventually projected] with N hp
    apply hp
    have bound := paddingIndex_bound hAr hbr N
    rw [Real.rpow_natCast] at bound
    exact_mod_cast bound
  let G (N : ℕ) : SubcubicGrid N := if hp : good N then hp.some.grid else fallbackGrid N
  refine ⟨G, ?_⟩
  let source (i : ℕ) := degreeBorderSize i (f i)
  let target (N : ℕ) := degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge)
  apply borderSize_lower_of_indexed_padding (source := source) (target := target) hAr hbr
    (C := 2) (by norm_num) hε hδ hgap hlower
  filter_upwards [eventually_good] with N hp
  have hbnd := (hp.some.borderSize_le (n N))
  change (degreeBorderSize (n N) (f (n N)) : ℝ) ≤ 2 * ((N:ℝ)+1)^2 *
    (1+(degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge) : ℝ))
  dsimp only [G]
  rw [dite_eq_left hp]
  exact_mod_cast hbnd.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))

end IndependentSetGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} {d : V → ℕ}

namespace TrivalentTree

theorem output_bounded {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) : q ≤ D := by
  cases t with
  | port => exact h
  | branch => exact h.1

end TrivalentTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j D : ℕ}

variable [CommSemiring K]

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

omit [CommSemiring K] in
private theorem wireRead_root (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D) :
    (branch B l r).wireRead x y [] = (y (rootRole B l r)).val := by
  simp [wireRead, rootRole]

omit [CommSemiring K] in
private theorem wireRead_left (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D)
    (p : List Bool) :
    (branch B l r).wireRead x y (false :: p) = l.wireRead x (y ∘ leftRole B l r) p := by
  by_cases h : p ∈ l.branchAddresses <;> simp [wireRead, h, leafRead, leftRole]

omit [CommSemiring K] in
private theorem wireRead_right (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D)
    (p : List Bool) :
    (branch B l r).wireRead x y (true :: p) = r.wireRead x (y ∘ rightRole B l r) p := by
  by_cases h : p ∈ r.branchAddresses <;> simp [wireRead, h, leafRead, rightRole]

private theorem roleProduct_branch (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D) :
    (branch B l r).roleProduct x y =
    (BranchData.mk q i j B l r).paddedCoeff (y (rootRole B l r)).val
        (l.wireRead x (y ∘ leftRole B l r) []) (r.wireRead x (y ∘ rightRole B l r) []) *
      (l.roleProduct x (y ∘ leftRole B l r) * r.roleProduct x (y ∘ rightRole B l r)) := by
  unfold roleProduct
  rw [← (branchRoleEquiv B l r).symm.prod_comp]
  simp [Fintype.prod_sum_type, rootRole, leftRole, rightRole, wireRead_root, wireRead_left,
    wireRead_right, branchAt]

end

private theorem sum_two_outputs
    {A B : Type*} [Fintype A] [Fintype B]
    (readL : A → ℕ) (readR : B → ℕ) (P : A → K) (Q : B → K)
    (L : Fin i → K) (R : Fin j → K)
    (hL : ∀ f : ℕ → K, (∑ a, f (readL a) * P a) = ∑ u, f u.val * L u)
    (hR : ∀ f : ℕ → K, (∑ b, f (readR b) * Q b) = ∑ v, f v.val * R v)
    (T : ℕ → ℕ → K) :
    (∑ a, ∑ b, T (readL a) (readR b) * (P a * Q b)) =
      ∑ u, ∑ v, T u.val v.val * L u * R v := by
  calc
    _ = ∑ a, (∑ v, T (readL a) v.val * R v) * P a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← hR (T (readL a)), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ u, (∑ v, T u.val v.val * R v) * L u := hL (fun z => ∑ v, T z v.val * R v)
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem sum_roleProduct (t : TrivalentTree K d q) (hb : t.Bounded D)
    (x : ∀ v, Fin (d v)) (f : ℕ → K) :
    (∑ y : t.Role → Fin D, f (t.wireRead x y []) * t.roleProduct x y) =
      ∑ c : Fin q, f c.val * t.eval x c := by
  induction t generalizing f with
  | port v =>
    let _ : IsEmpty ((port (K := K) (d := d) v).Role) :=
      ⟨fun a => Finset.notMem_empty a.val a.property⟩
    simp [roleProduct, wireRead, branchAddresses, leafRead, eval, boundaryValue,
      mul_ite]
  | @branch q i j B l r hl hr =>
    let A := BranchData.mk q i j B l r
    rw [← (branchAssignments B l r).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, wireRead_root, roleProduct_branch]
    change (∑ z : Fin D, ∑ yl : l.Role → Fin D, ∑ yr : r.Role → Fin D,
      f z.val * (A.paddedCoeff z.val (l.wireRead x yl []) (r.wireRead x yr []) *
        (l.roleProduct x yl * r.roleProduct x yr))) = _
    simp_rw [← Finset.mul_sum]
    have hc (z : Fin D) :
        (∑ yl : l.Role → Fin D, ∑ yr : r.Role → Fin D,
          A.paddedCoeff z.val (l.wireRead x yl []) (r.wireRead x yr []) *
            (l.roleProduct x yl * r.roleProduct x yr)) =
        ∑ a : Fin i, ∑ b : Fin j, A.paddedCoeff z.val a.val b.val * l.eval x a * r.eval x b :=
      sum_two_outputs _ _ _ _ _ _ (hl hb.2.1) (hr hb.2.2) _
    simp_rw [hc]
    symm
    apply Fintype.sum_of_injective (Fin.castLE hb.1) (Fin.castLE_injective _)
    · intro z hz
      have h : ¬ z.val < q := fun h => hz ⟨⟨z.val, h⟩, Fin.ext rfl⟩
      simp [A, BranchData.paddedCoeff, h]
    · intro z
      simp [A, BranchData.paddedCoeff, eval, triEval]

omit [CommSemiring K] in
private theorem wireRead_fixed (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (x : ∀ v, Fin (d v)) (c : Fin q) (y : t.InternalWire → Fin D)
    (hd : q ≤ D) (p : List Bool) :
    t.wireRead x ((t.rootAssignments h).symm (c.castLE hd, y)) p = t.fixedRead x c y p := by
  by_cases hp : p = []
  · subst p
    simp [wireRead, h, rootAssignments, fixedRead]
  · by_cases hp' : p ∈ t.branchAddresses <;>
      simp [wireRead, rootAssignments, fixedRead, hp, hp']

theorem eval_eq_sum_internal (t : TrivalentTree K d q) (hb : t.Bounded D)
    (hroot : [] ∈ t.branchAddresses) (x : ∀ v, Fin (d v)) (c : Fin q) :
    t.eval x c = ∑ y : t.InternalWire → Fin D, ∏ v : t.Role,
      (t.branchAt v).paddedCoeff (t.fixedRead x c y v.val)
        (t.fixedRead x c y (v.val ++ [false])) (t.fixedRead x c y (v.val ++ [true])) := by
  let hd := t.output_bounded hb
  have step := t.sum_roleProduct hb x (fun n => if n = c.val then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, if_true] at step
  rw [← step, ← (t.rootAssignments hroot).symm.sum_comp, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (c.castLE hd)]
  · apply Finset.sum_congr rfl
    intro y _
    have hc : t.fixedRead x c y [] = c.val := by simp [fixedRead]
    simp only [roleProduct, wireRead_fixed, hc, ite_true, if_true]
  · intro z hz
    have hzc : z.val ≠ c.val := fun h => hz (Fin.ext h)
    simp [wireRead, rootAssignments, hroot, hzc]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

universe u

namespace PortView

variable {A : Type u}

variable {G} (num : G.FourPortNumbering) (base : V → A)

theorem localTests_iff_vertex_edge (r : ℕ) (z : V → PortView A r) :
    LocalTests num base r z ↔ (∀ v, VertexTest num base v r (z v)) ∧
      ∀ e, EdgeTest num e r (z (G.tail e)) (z (G.head e)) := by
  cases r with
  | zero => exact ⟨fun h => ⟨h, fun _ => ⟨trivial, trivial⟩⟩, fun h => h.1⟩
  | succ r =>
    constructor
    · intro h
      have hp {v : V} (p : G.Port v) : PortTest num p (r + 1) (z v) (z (G.vertex p.1.1 (!p.1.2))) := by
        simpa only [PortTest, portStep_port, Option.map_some] using (h v).2 (num v p)
      exact ⟨fun v => ⟨(h v).1, fun i hi => by rw [(h v).2, portStep_missing _ _ _ _ hi]; rfl⟩,
        fun e => ⟨hp (v := G.tail e) ⟨(e, false), rfl⟩, hp (v := G.head e) ⟨(e, true), rfl⟩⟩⟩
    · rintro ⟨hv, he⟩ v
      refine ⟨(hv v).1, fun i => ?_⟩
      by_cases h : ∃ p : G.Port v, num v p = i
      · obtain ⟨⟨⟨e, b⟩, rfl⟩, rfl⟩ := h
        rw [portStep_port, Option.map_some]
        cases b with
        | false => exact (he e).1
        | true => exact (he e).2
      · rw [portStep_missing _ _ _ _ h]
        exact (hv v).2 i h

private theorem truncate_actual (r : ℕ) (v : V) :
    truncate r (actual num base (r + 1) v) = actual num base r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    apply Prod.ext
    · rfl
    · funext i
      change (((G.portStep num v i).map (fun a => (a.2, actual num base (r + 1) a.1))).map _) = _
      cases h : G.portStep num v i with
      | none => change _ = (G.portStep num v i).map _; rw [h]; rfl
      | some a =>
        change some (a.2, truncate r (actual num base (r + 1) a.1)) = (G.portStep num v i).map _
        rw [h, ih]
        rfl

theorem actual_valid (r : ℕ) : LocalTests num base r (actual num base r) := by
  cases r with
  | zero => exact fun _ => rfl
  | succ r =>
    intro v
    refine ⟨rfl, fun i => ?_⟩
    change (G.portStep num v i).map _ = (G.portStep num v i).map _
    simp only [truncate_actual]

private theorem truncate_valid {r : ℕ} {z : V → PortView A (r + 1)}
    (hz : LocalTests num base (r + 1) z) : LocalTests num base r (fun v => truncate r (z v)) := by
  cases r with
  | zero => exact fun v => (hz v).1
  | succ r =>
    intro v
    refine ⟨(hz v).1, fun i => ?_⟩
    change ((z v).2 i).map _ = _
    rw [(hz v).2]
    cases G.portStep num v i <;> rfl

theorem localTests_iff {r : ℕ} (z : V → PortView A r) :
    LocalTests num base r z ↔ z = actual num base r := by
  refine ⟨fun hz => ?_, fun he => he ▸ actual_valid num base r⟩
  induction r with
  | zero => exact funext hz
  | succ r ih =>
    have h := ih (fun v => truncate r (z v)) (truncate_valid num base hz)
    funext v
    apply Prod.ext (hz v).1
    funext i
    have hh (w : V) : truncate r (z w) = actual num base r w := congrFun h w
    change (z v).2 i = (G.portStep num v i).map (fun a => (a.2, actual num base r a.1))
    simpa only [hh] using (hz v).2 i

theorem exists_bitEncoding [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Nonempty (PortView A r ↪ (Fin (((d + 12) * 5 ^ r) * Nat.clog 2 (2 * N)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm, pow_mul]
  exact (card_le_pow r hN hA).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end PortView
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.TrivalentTree

open PortGraph
open scoped Classical

variable {K V : Type*} {d : V → ℕ} {q : ℕ}

theorem openSlotEquiv_apply (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) (p : t.internalGraph.Port v ⊕ {s : t.Stub // t.attach h s = v}) :
    t.openSlotEquiv h v p = slotOfPosition (t.endPosition h ((t.openDartEquiv h v) p).val) := rfl

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q : ℕ}

theorem map_leafRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) :
    t.leafPaths.map (t.leafRead x) = t.labels.map (fun v => (x v).val) := by
  induction t with
  | port => rfl
  | branch B l r hl hr =>
    simp only [leafPaths, labels, List.map_append, List.map_map, Function.comp_def, leafRead, hl, hr]

theorem leafRead_eq_named (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (p : t.Leaf) :
    t.leafRead x p.val = (x (t.leafName p)).val := by
  classical
  let i := ((t.leafPaths_nodup).getEquiv t.leafPaths).symm p
  have hget : t.leafPaths.get i = p.val := congrArg Subtype.val
    (((t.leafPaths_nodup).getEquiv t.leafPaths).apply_symm_apply p)
  have hl : i.val < t.labels.length := t.leafPaths_length ▸ i.isLt
  have he := congrArg (fun l : List ℕ => l[i.val]?) (t.map_leafRead x)
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem hl] at he
  exact hget ▸ Option.some.inj he

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

open Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

namespace HasFormula

theorem mono {a b : ℕ} {p : MvPolynomial I F} (hp : HasFormula a p) (h : a ≤ b) :
    HasFormula b p := by
  obtain ⟨e, he, hc⟩ := hp
  exact ⟨e, he, hc.trans h⟩

theorem const (c : F) : HasFormula 1 (C c : MvPolynomial I F) :=
  ⟨.constant c, rfl, le_rfl⟩

theorem input (i : I) : HasFormula 1 (X i : MvPolynomial I F) :=
  ⟨.input i, rfl, le_rfl⟩

theorem add {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p + r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.add e f, rfl, by simp only [Expression.cost]; omega⟩

theorem mul {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p * r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.mul e f, rfl, by simp only [Expression.cost]; omega⟩

theorem finSum {n W : ℕ} {p : Fin n → MvPolynomial I F} (hW : 1 ≤ W)
    (hp : ∀ a, HasFormula W (p a)) : HasFormula ((n + 1) * W) (∑ a, p a) := by
  induction n with
  | zero =>
    simpa using (const (I := I) (0 : F)).mono hW
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact ((hp 0).add (ih (fun a ↦ hp a.succ))).mono (by rw [Nat.succ_mul (n + 1) W, Nat.add_comm])

end HasFormula

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {V K : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D : ℕ) {A : t.Stub → Type}
variable (read : (s : t.Stub) → A s → ℕ)

private theorem localCoordinate_end (v : t.Role) (e : t.TreeEnd) (he : t.endOwner h e = v)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition (t.endPosition h e)) = t.globalRead D read y z e := by
  let p := (t.openDartEquiv h v).symm ⟨e,he⟩
  have hp : t.openSlotEquiv h v p = slotOfPosition (t.endPosition h e) := by
    rw [openSlotEquiv_apply, Equiv.apply_symm_apply]
  rw [← hp, localCoordinate, Equiv.symm_apply_apply]
  cases e with
  | inl => rfl
  | inr => rfl

private theorem localCoordinate_eq_fixedRead (v : t.Role) (x : ∀ v, Fin (d v)) (c : Fin q)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s)
    (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val)
    (pos : Option Bool) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition pos) =
      t.fixedRead x c y (match pos with | none => v.val | some b => v.val ++ [b]) := by
  cases pos with
  | none =>
    have he := t.localCoordinate_end h D read v (t.openOutputEnd v) (t.owner_openOutputEnd h v) y z
    rw [position_openOutputEnd] at he
    rw [he]
    by_cases hv : v.val = []
    · simp [openOutputEnd, fixedRead, hv, globalRead, hout]
    · simp [openOutputEnd, fixedRead, hv, globalRead, v.property]
  | some b =>
    have he := t.localCoordinate_end h D read v (t.openChildEnd v b) (t.owner_openChildEnd h v b) y z
    rw [position_openChildEnd] at he
    rw [he]
    by_cases hv : v.val ++ [b] ∈ t.branchAddresses
    · simp [openChildEnd, fixedRead, hv, globalRead]
    · simp [openChildEnd, fixedRead, hv, globalRead, hleaf]

theorem openNetwork_expansion [CommSemiring K] (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = ∑ y : t.InternalWire → Fin D, ∏ v : t.Role,
      (t.branchAt v).paddedCoeff (t.fixedRead x c y v.val)
        (t.fixedRead x c y (v.val ++ [false])) (t.fixedRead x c y (v.val ++ [true])) := by
  unfold OpenNetwork.eval
  refine Finset.sum_congr ?_ ?_
  · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

  intro y _
  apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro v _
  simp only [openNetwork, slotTensor]
  congr 1
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf none
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some false)
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some true)

theorem eval_openNetwork [CommSemiring K] (hb : t.Bounded D) (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = t.eval x c :=
  (t.openNetwork_expansion h D read x c z hout hleaf).trans (t.eval_eq_sum_internal hb h x c).symm

section Formula

variable {F I : Type*} [Field F]

theorem exists_entry_at (u : TrivalentTree K d q) (v : u.Role)
    (a : Fin (u.branchAt v).q) (b : Fin (u.branchAt v).i) (c : Fin (u.branchAt v).j) :
    ∃ e : u.Entry, u.entry e = (u.branchAt v).coeff a b c := by
  induction u with
  | port => exact False.elim (Finset.notMem_empty _ v.property)
  | branch B l r hl hr =>
    obtain ⟨_ | (v | v), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v
    · exact ⟨.inl (a,b,c), rfl⟩
    · obtain ⟨e,he⟩ := hl v a b c
      exact ⟨.inr (.inl e), he⟩
    · obtain ⟨e,he⟩ := hr v a b c
      exact ⟨.inr (.inr e), he⟩

theorem slotTensor_eq_zero_or_entry [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) :
    t.slotTensor v z = 0 ∨ ∃ e : t.Entry, t.slotTensor v z = t.entry e := by
  unfold slotTensor BranchData.paddedCoeff
  split_ifs with ha hb hc
  · obtain ⟨e,he⟩ := t.exists_entry_at v ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩
    exact .inr ⟨e, he.symm⟩
  all_goals exact .inl rfl

theorem hasFormula_slotTensor (u : TrivalentTree (MvPolynomial I F) d q) {W : ℕ}
    (hW : 1 ≤ W) (hf : u.FormulaBound W) (v : u.Role) (z : Fin 3 → ℕ) :
    HasFormula W (u.slotTensor v z) := by
  obtain hz | ⟨e,he⟩ := u.slotTensor_eq_zero_or_entry v z
  · rw [hz]
    simpa using (HasFormula.const (I := I) (0 : F)).mono hW
  · exact he ▸ hf e

end Formula

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace PortGraph

open PlanarPatch

variable {V E B J : Type*} (G : PortGraph V E) (attach : B → V) (order : V ⊕ B ≃ J)

variable [Fintype V] [Fintype B] [Fintype E]

theorem total_ports_with_stubs :
    ∑ v, (Fintype.card (G.Port v) + Fintype.card {b // attach b = v}) =
      Fintype.card E * 2 + Fintype.card B := by
  rw [Finset.sum_add_distrib, ← Fintype.card_sigma, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : E × Bool => G.vertex t.1 t.2),
    Fintype.card_congr (Equiv.sigmaFiberEquiv attach), Fintype.card_prod, Fintype.card_bool]

theorem closed_size_bounds {K : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4) :
    Fintype.card (V ⊕ B) ≤ 5*K ∧ Fintype.card (E ⊕ B) ≤ 4*K := by
  have hp := G.total_ports_with_stubs attach
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdeg v)
  rw [hp] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Fintype.card E * 2 + Fintype.card B ≤ Fintype.card V * 4 at h
  simp only [Fintype.card_sum]
  omega

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D U : ℕ) (e : S ≃ t.Stub)

theorem namedTable_stub_lt [CommSemiring K] {v a s}
    (hn : t.namedTable h D U e v a s ≠ 0) (b) : (s b).val < U := by
  by_contra! hn'
  exact hn (ite_eq_right (fun hall => (hall b).not_ge hn'))

theorem hasFormula_namedTable {F I : Type*} [Field F] (u : TrivalentTree (MvPolynomial I F) d q)
    (h : [] ∈ u.branchAddresses) (D U : ℕ) (e : S ≃ u.Stub) {W : ℕ}
    (hW : 1 ≤ W) (hf : u.FormulaBound W) (v a s) :
    HasFormula W (u.namedTable h D U e v a s) := by
  unfold namedTable
  split
  · exact u.hasFormula_slotTensor hW hf _ _
  · simpa using (HasFormula.const (I := I) (0 : F)).mono hW

theorem openValue_namedTable_eq_network [CommSemiring K] (z : S → Fin D) (hz : ∀ s, (z s).val < U) :
    t.internalGraph.openValue (t.attach h ∘ e) (t.namedTable h D U e) z =
      (t.openNetwork h D (A := fun _ => Fin D) (fun _ a => a.val)).eval (fun p => z (e.symm p)) := by
  unfold openValue OpenNetwork.eval
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro y _
  refine Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro v _
  have legal (b : {b // (t.attach h ∘ e) b = v}) : (z b.val).val < U := hz b.val
  simp only [namedTable, legal, implies_true, ite_true, if_true, openNetwork]
  change t.slotTensor v _ = t.slotTensor v _
  apply congrArg
  funext i
  simp only [localCoordinate, namedSlotEquiv, Equiv.symm_trans_apply,
    Equiv.sumCongr_symm]
  cases (t.openSlotEquiv h v).symm i <;> rfl

theorem openValue_namedTable [CommSemiring K] (t : TrivalentTree K (fun _ : V => U) U)
    (h : [] ∈ t.branchAddresses) (D : ℕ) (hb : t.Bounded D) (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels)
    (x : V → Fin U) (hd : U ≤ D) :
    t.internalGraph.openValue (t.attach h ∘ (t.stubNames out nd all).symm)
      (t.namedTable h D U (t.stubNames out nd all).symm) (fun v => (x v).castLE hd) =
      t.eval x (x out) := by
  refine (t.openValue_namedTable_eq_network h D U (t.stubNames out nd all).symm
    (fun v => (x v).castLE hd) (fun v => (x v).isLt)).trans ?_
  apply t.eval_openNetwork h D _ hb x (x out)
  · rfl
  · intro p
    exact (t.leafRead_eq_named x p).symm

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open SiteTensor

namespace PlanarPatch

open MvPolynomial

theorem HasFormula.fintypeSum {F I A : Type*} [Field F] [Fintype A] {C : ℕ}
    {p : A → MvPolynomial I F} (hC : 1 ≤ C) (hp : ∀ a, HasFormula C (p a)) :
    HasFormula ((Fintype.card A + 1) * C) (∑ a, p a) := by
  let e := (Fintype.equivFin A).symm
  rw [← e.sum_comp p]
  exact HasFormula.finSum hC (fun i => hp (e i))

end PlanarPatch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open PlanarPatch Arithmetic

private theorem prod_inputs {F I V : Type*} [Field F] [Fintype V]
    (p : V → MvPolynomial I F) (hp : ∀ v, HasFormula 1 (p v)) :
    HasFormula (Fintype.card V + 1) (∏ v, p v) := by
  have h (s : Finset V) : HasFormula (s.card + 1) (∏ v ∈ s, p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using HasFormula.const (I := I) (1 : F)
    | insert a s ha ih =>
      simpa [ha, Nat.add_comm, Nat.add_left_comm] using (hp a).mul ih
  simpa using h Finset.univ

theorem PortGraph.small_stub_formula {V E B F I : Type*} [Fintype V] [Fintype E] [Field F]
    (G : PortGraph V E) (attach : B → V) (q : ℕ)
    (U : G.StubTable attach (Fin q) (MvPolynomial I F)) (hU : ∀ v a s, HasFormula 1 (U v a s))
    (x : B → Fin q) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1)) (G.openValue attach U x) :=
  HasFormula.fintypeSum (by omega) (fun y => prod_inputs _ (fun v => hU v _ _))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ReplacementTemplate

open PlanarPatch Arithmetic

variable {B : Type} (direction : B → Bool) {q D : ℕ} {R : Type*}

theorem single_openValue [CommSemiring R] (U : (B → Fin q) → R) (x : B → Fin D) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction U) x = padStubs U x := by
  change (∑ _y : Empty → Fin D, ∏ _v : Unit, padStubs U x) = padStubs U x
  simp

theorem single_openValue_old {V E : Type*} [Fintype V] [Fintype E] [CommSemiring R]
    (G : PortGraph V E) (attach : B → V) (U : G.StubTable attach (Fin q) R)
    (hq : q ≤ D) (x : B → Fin q) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction (G.openValue attach U)) (fun b => (x b).castLE hq) =
      G.openValue attach U x :=
  (single_openValue direction (G.openValue attach U) (fun b => (x b).castLE hq)).trans
    (padStubs_castLE hq _ x)

variable {V E F I : Type*} [Fintype V] [Fintype E] [Field F]
  (G : PortGraph V E) (attach : B → V)

theorem singleCoefficient_hasFormula (U : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1))
      (singleCoefficient direction (G.openValue attach U) v a) := by
  unfold singleCoefficient padStubs
  split
  · exact G.small_stub_formula attach q U hU _
  · exact (show HasFormula 1 (0 : MvPolynomial I F) by simpa using HasFormula.const (I := I) (0 : F)).mono
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem singleCoefficient_hasFormula_bound [Fintype B] {K w : ℕ}
    (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula (2^((5*K+5)*(w+1))) (singleCoefficient direction (G.openValue attach U) v a) := by
  apply (singleCoefficient_hasFormula direction G attach U hU v a).mono
  have he : Fintype.card E ≤ 4*K := by
    have h := (G.closed_size_bounds attach hK hdeg).2
    rw [Fintype.card_sum] at h
    omega
  have hr : 2^(w*(4*K))+1 ≤ 2^(w*(4*K)+1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (w*(4*K)); omega
  calc
    _ = (2^(w*Fintype.card E)+1) * (Fintype.card V+1) := by simp [pow_mul]
    _ ≤ 2^(w*(4*K)+1) * 2^(K+1) := Nat.mul_le_mul
      ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w he)) 1).trans hr)
      ((Nat.succ_le_succ hK).trans Nat.lt_two_pow_self.le)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarFace

open Equiv Equiv.Perm
open HyperbolicObstruction.PictureSwitch

variable {D : Type*} [LinearOrder D] [Fintype D] (φ : Perm D)

theorem canonical_valid : Valid φ (fun d => (leastPort φ d, forwardDistance φ d)) :=
  ⟨leastPort_apply φ, fun _ => leastPort_le φ .rfl, fun _ => (forwardDistance_zero_iff φ).2,
    fun _ => forwardDistance_succ φ⟩

variable {φ} {record : D → D × ℕ}

variable (φ)

theorem card_minima : ((minima φ).card : ℤ) = cycles φ := by
  rw [cycles_eq_card_classes]
  have h : (minima φ).card = Nat.card (VertexClasses φ) := by
    simpa only [Nat.card_eq_fintype_card (α := ↥(minima φ)), Fintype.card_coe] using
      (Nat.card_congr (classEquivMinima φ)).symm
  exact_mod_cast h

theorem faceCount_dartless [IsEmpty D] (record : D → D × ℕ) : faceCount record = 1 := by
  simp [faceCount]

variable {φ} in
theorem faceCount_eq_cycles [Nonempty D] (h : Valid φ record) :
    (faceCount record : ℤ) = cycles φ := by
  classical
  unfold faceCount
  simp only [Fintype.card_ne_zero, ↓reduceIte]
  have he : (Finset.univ.filter fun d => (record d).1 = d) = minima φ := by
    ext d
    simp [h.eq_leastPort]
  rw [he, card_minima]

end PlanarFace

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*}
variable (key : V ↪ ℕ)

theorem nameList_injective : Function.Injective (nameList key) := by
  intro P Q h
  apply Finset.map_injective key
  simpa [nameList] using congrArg List.toFinset h

variable [DecidableEq V]

theorem selected_nonempty {C : Finset (Finset V)} (hC : C.Nonempty) :
    (selected key C).Nonempty := by
  obtain ⟨P, hP, hmin⟩ := C.exists_min_image (nameList key) hC
  exact ⟨P, (mem_selected key).2 ⟨hP, fun Q hQ _ => hmin Q hQ⟩⟩

theorem selected_disjoint {C : Finset (Finset V)} {P Q : Finset V}
    (hP : P ∈ selected key C) (hQ : Q ∈ selected key C) (hne : P ≠ Q) :
    Disjoint P Q := by
  obtain ⟨hPC, hPmin⟩ := (mem_selected key).1 hP
  obtain ⟨hQC, hQmin⟩ := (mem_selected key).1 hQ
  by_contra hmeet
  have hmeet' : ¬ Disjoint Q P := fun h => hmeet h.symm
  exact hne (nameList_injective key (le_antisymm (hPmin Q hQC hmeet) (hQmin P hPC hmeet')))

variable (candidates : Finset V → Finset (Finset V))

theorem nextRemaining_subset (R : Finset V) : nextRemaining key candidates R ⊆ R :=
  Finset.sdiff_subset

theorem residual_antitone (R : Finset V) : Antitone (residual key candidates R) :=
  antitone_nat_of_succ_le fun _ => nextRemaining_subset key candidates _

theorem residual_next (R : Finset V) (t : ℕ) :
    residual key candidates (nextRemaining key candidates R) t = residual key candidates R (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (nextRemaining key candidates) ih

theorem mem_patchRounds {R : Finset V} {B : Finset (Finset V)} {n : ℕ} :
    B ∈ patchRounds key candidates R n ↔
      ∃ t < n, B = roundSelected key candidates (residual key candidates R t) := by
  induction n generalizing R with
  | zero => simp [patchRounds]
  | succ n ih =>
    simp only [patchRounds, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨t+1, Nat.succ_lt_succ ht, (residual_next key candidates R t) ▸ h⟩
    · rintro ⟨_ | t, ht, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, Nat.lt_of_succ_lt_succ ht, (residual_next key candidates R t).symm ▸ h⟩

variable (hsound : ∀ ⦃R P⦄, P ∈ candidates R → P.Nonempty ∧ P ⊆ R)
    (hexists : ∀ ⦃R⦄, R.Nonempty → (candidates R).Nonempty)

include hsound in
theorem roundSelected_sound {R P : Finset V} (hP : P ∈ roundSelected key candidates R) :
    P.Nonempty ∧ P ⊆ R := hsound ((mem_selected key).1 hP).1

include hsound hexists in
theorem nextRemaining_ssubset {R : Finset V} (hR : R.Nonempty) :
    nextRemaining key candidates R ⊂ R := by
  obtain ⟨P, hP⟩ := selected_nonempty key (hexists hR)
  have ⟨v, hv⟩ := (roundSelected_sound key candidates hsound hP).1
  apply Finset.sdiff_ssubset
  · intro u hu
    obtain ⟨Q, hQ, huQ⟩ := Finset.mem_biUnion.mp hu
    exact (roundSelected_sound key candidates hsound hQ).2 huQ
  · exact ⟨v, Finset.mem_biUnion.mpr ⟨P, hP, hv⟩⟩

include hsound hexists in
theorem residual_card_le (R : Finset V) (t : ℕ) :
    (residual key candidates R t).card ≤ R.card - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : (residual key candidates R t).Nonempty
    · have hd := Finset.card_lt_card (nextRemaining_ssubset key candidates hsound hexists h)
      rw [residual_succ]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, nextRemaining]

include hsound hexists in

theorem residual_eq_empty {R : Finset V} {N : ℕ} (hN : R.card ≤ N) :
    residual key candidates R N = ∅ := by
  have h := residual_card_le key candidates hsound hexists R N
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.trans (by omega)))

theorem disjoint_later_residual {R P : Finset V} {t u : ℕ} (htu : t < u)
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) :
    Disjoint P (residual key candidates R u) := by
  refine Finset.disjoint_left.mpr fun v hv hvr => ?_
  have h := residual_antitone key candidates R htu hvr
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨P, hP, hv⟩)

theorem mem_residual_iff {v : V} (R : Finset V) (n : ℕ) :
    v ∈ residual key candidates R n ↔ v ∈ R ∧
      ∀ t < n, ∀ P ∈ roundSelected key candidates (residual key candidates R t), v ∉ P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [residual_succ, nextRemaining, Finset.mem_sdiff, ih]
    simp only [Finset.mem_biUnion, id_eq, not_exists, not_and]
    constructor
    · rintro ⟨⟨hvr, hold⟩, hnew⟩
      refine ⟨hvr, fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · exact hold t h
      · exact hnew
    · rintro ⟨hvr, h⟩
      exact ⟨⟨hvr, fun t ht => h t (Nat.lt_succ_of_lt ht)⟩, h n (Nat.lt_succ_self n)⟩

include hsound in

theorem removal_unique {R P Q : Finset V} {v : V} {t u : ℕ}
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) (hvP : v ∈ P)
    (hQ : Q ∈ roundSelected key candidates (residual key candidates R u)) (hvQ : v ∈ Q) :
    (u, Q) = (t, P) := by
  obtain hlt | rfl | hgt := lt_trichotomy u t
  · have hd := disjoint_later_residual key candidates hlt hQ
    exact (Finset.disjoint_left.mp hd hvQ ((roundSelected_sound key candidates hsound hP).2 hvP)).elim
  · have heq : Q = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (selected_disjoint key hQ hP hne) hvQ hvP
    rw [heq]
  · have hd := disjoint_later_residual key candidates hgt hP
    exact (Finset.disjoint_left.mp hd hvP ((roundSelected_sound key candidates hsound hQ).2 hvQ)).elim

include hsound hexists in

theorem existsUnique_removal {R : Finset V} {v : V} (hv : v ∈ R) :
    ∃! b : ℕ × Finset V, b.1 < R.card ∧
      b.2 ∈ roundSelected key candidates (residual key candidates R b.1) ∧ v ∈ b.2 := by
  classical
  have hn : v ∉ residual key candidates R R.card := by
    rw [residual_eq_empty key candidates hsound hexists le_rfl]
    exact Finset.notMem_empty _
  rw [mem_residual_iff, not_and] at hn
  obtain ⟨t, ht, P, hP, hvP⟩ : ∃ t < R.card,
      ∃ P ∈ roundSelected key candidates (residual key candidates R t), v ∈ P := by
    simpa using hn hv
  refine ⟨(t,P), ⟨ht, hP, hvP⟩, ?_⟩
  rintro ⟨u, Q⟩ ⟨_, hQ, hvQ⟩
  exact removal_unique key candidates hsound hP hvP hQ hvQ

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [DecidableEq V]
variable (key : V ↪ ℕ) (candidates : Finset V → Finset (Finset V))

variable {R : Finset V} {N : ℕ} {record : V → ℕ × ℕ}

theorem reportedRemaining_eq_of_valid (hc : RecordsValid key candidates R N record) (t : ℕ) :
    reportedRemaining R record t = residual key candidates R t := by
  induction t with
  | zero =>
    ext v
    exact Finset.mem_filter.trans ⟨And.left, fun hv => ⟨hv, (hc.1 v hv).1⟩⟩
  | succ t ih =>
    rw [residual_succ, ← ih, nextRemaining]
    ext v
    simp only [reportedRemaining, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨hv, ht⟩
      have ht' : t < (record v).1 := by omega
      exact ⟨⟨hv, ht'⟩, fun h => (by omega : (record v).1 ≠ t + 1) ((hc.2 v hv t ht').1.2 h)⟩
    · rintro ⟨⟨hv, ht⟩, hm⟩
      have hne : (record v).1 ≠ t + 1 := fun h => hm ((hc.2 v hv t ht).1.1 h)
      exact ⟨hv, by omega⟩

variable (hsound : ∀ ⦃S P⦄, P ∈ candidates S → P.Nonempty ∧ P ⊆ S)
    (hexists : ∀ ⦃S⦄, S.Nonempty → (candidates S).Nonempty)

include hsound in

theorem record_eq_of_valid (hc : RecordsValid key candidates R N record)
    {t : ℕ} {P : Finset V} {v : V}
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) (hvP : v ∈ P) :
    record v = (t + 1, leastName key P) := by
  have hvr := (roundSelected_sound key candidates hsound hP).2 hvP
  rw [← reportedRemaining_eq_of_valid key candidates hc t] at hP hvr
  obtain ⟨hvR, ht⟩ := Finset.mem_filter.mp hvr
  have h := hc.2 v hvR t ht
  exact Prod.ext (h.1.2 ⟨P,hP,hvP⟩) (h.2 P hP hvP)

include hsound hexists in

theorem recordsValid_unique {a b : V → ℕ × ℕ}
    (ha : RecordsValid key candidates R N a) (hb : RecordsValid key candidates R N b)
    (v : V) (hv : v ∈ R) : a v = b v := by
  obtain ⟨⟨t, P⟩, ⟨_, hP, hvP⟩, _⟩ := existsUnique_removal key candidates hsound hexists hv
  exact (record_eq_of_valid key candidates hsound ha hP hvP).trans
    (record_eq_of_valid key candidates hsound hb hP hvP).symm

include hsound in
private theorem mem_residual_until {v : V} {P : Finset V} {s : ℕ}
    (hP : P ∈ roundSelected key candidates (residual key candidates R s))
    (hvP : v ∈ P) (t : ℕ) : v ∈ residual key candidates R t ↔ t ≤ s := by
  refine ⟨fun hv => le_of_not_gt fun hst => ?_, fun hts => ?_⟩
  · exact Finset.disjoint_left.mp (disjoint_later_residual key candidates hst hP) hvP hv
  · exact residual_antitone key candidates R hts ((roundSelected_sound key candidates hsound hP).2 hvP)

include hsound hexists in

theorem exists_recordsValid (hN : R.card ≤ N) :
    ∃ record : V → ℕ × ℕ, RecordsValid key candidates R N record := by
  classical
  choose b hb using fun v : R => (existsUnique_removal key candidates hsound hexists v.property).exists
  let record (v : V) : ℕ × ℕ :=
    if h : v ∈ R then ((b ⟨v,h⟩).1 + 1, leastName key (b ⟨v,h⟩).2) else (0,0)
  have hrecord (v : V) (hv : v ∈ R) :
      record v = ((b ⟨v,hv⟩).1 + 1, leastName key (b ⟨v,hv⟩).2) := by simp [record, hv]
  have hsets (t : ℕ) : reportedRemaining R record t = residual key candidates R t := by
    ext v
    rw [reportedRemaining, Finset.mem_filter]
    by_cases hv : v ∈ R
    · obtain ⟨_, hP, hvP⟩ := hb ⟨v,hv⟩
      rw [hrecord v hv, mem_residual_until key candidates hsound hP hvP]
      exact (and_iff_right hv).trans Nat.lt_succ_iff
    · simp only [hv, false_and, false_iff]
      exact fun h => hv (residual_antitone key candidates R (Nat.zero_le t) h)
  refine ⟨record, ?_, ?_⟩
  · intro v hv
    rw [hrecord v hv]
    exact ⟨Nat.succ_pos _, (hb ⟨v,hv⟩).1.trans_le hN⟩
  · intro v hv t _
    dsimp only
    rw [hsets, hrecord v hv]
    let i : R := ⟨v,hv⟩
    obtain ⟨_, hP, hvP⟩ := hb i
    constructor
    · constructor
      · intro ht
        have h : (b i).1 = t := Nat.succ.inj ht
        exact ⟨(b i).2, h ▸ hP, hvP⟩
      · rintro ⟨Q, hQ, hvQ⟩
        have h := removal_unique key candidates hsound hP hvP hQ hvQ
        exact congrArg Nat.succ (congrArg Prod.fst h).symm
    · intro Q hQ hvQ
      have h := removal_unique key candidates hsound hP hvP hQ hvQ
      exact congrArg (leastName key) (congrArg Prod.snd h).symm

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

variable [DecidableEq V] [Fintype E]

theorem boundary_mono (tail head : E → V) (P : Finset V) {R S : Finset V} (h : R ⊆ S) :
    boundary tail head R P ⊆ boundary tail head S P := by
  intro e he
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at he ⊢
  exact he.imp (fun ⟨ht, hh, hp⟩ => ⟨ht, h hh, hp⟩) (fun ⟨hh, ht, hp⟩ => ⟨hh, h ht, hp⟩)

theorem Candidate.shrink {tail head : E → V} {K : ℕ} {ε : ℝ} {R S P : Finset V}
    (hP : Candidate tail head K ε R P) (hS : S ⊆ R) (hPS : P ⊆ S) :
    Candidate tail head K ε S P :=
  ⟨hP.1, hPS, hP.2.2.1, hP.2.2.2.1,
    (Nat.cast_le.mpr (Finset.card_le_card (boundary_mono tail head P hS))).trans hP.2.2.2.2⟩

theorem crossing_insert_subset [DecidableEq E] (tail head : E → V) (R P : Finset V)
    (blocks : Finset (Finset V)) :
    crossing tail head R (insert P blocks) ⊆
      boundary tail head R P ∪ crossing tail head (R \ P) blocks := by
  classical
  intro e he
  simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨htR, hhR, hsep⟩ := he
  by_cases ht : tail e ∈ P
  · have hh : head e ∉ P := fun h => hsep ⟨P, Finset.mem_insert_self .., ht, h⟩
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl ⟨ht, Finset.mem_sdiff.mpr ⟨hhR, hh⟩⟩⟩)
  by_cases hh : head e ∈ P
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr ⟨hh, Finset.mem_sdiff.mpr ⟨htR, ht⟩⟩⟩)
  apply Finset.mem_union_right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨htR, ht⟩, Finset.mem_sdiff.mpr ⟨hhR, hh⟩, ?_⟩
  rintro ⟨Q, hQ, htQ, hhQ⟩
  exact hsep ⟨Q, Finset.mem_insert_of_mem hQ, htQ, hhQ⟩

theorem Peeling.partition {tail head : E → V} {K : ℕ} {ε : ℝ}
    {R : Finset V} {blocks : Finset (Finset V)} (h : Peeling tail head K ε R blocks) :
    blocks.biUnion id = R ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K) ∧
      ((crossing tail head R blocks).card : ℝ) ≤ ε * R.card := by
  classical
  induction h with
  | empty =>
    simp [crossing]
  | @cons R P blocks hP _ ih =>
    rcases ih with ⟨hcover, hdisj, hsize, hbudget⟩
    have hblock : ∀ Q ∈ blocks, Q ⊆ R \ P := by
      intro Q hQ v hv
      rw [← hcover]
      exact Finset.mem_biUnion.mpr ⟨Q, hQ, hv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert, id_eq, hcover, Finset.union_sdiff_of_subset hP.2.1]
    · intro A hA B hB hne
      rw [Finset.mem_coe, Finset.mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun x hx hxB => (Finset.mem_sdiff.mp (hblock _ hB hxB)).2 hx
      · exact Finset.disjoint_left.mpr fun x hx hxP => (Finset.mem_sdiff.mp (hblock _ hA hx)).2 hxP
      · exact hdisj hA hB hne
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨hP.1, hP.2.2.1, hP.2.2.2.1⟩
      · exact hsize Q hQ
    · have hc : (R \ P).card + P.card = R.card := Finset.card_sdiff_add_card_eq_card hP.2.1
      have hcast : ((R \ P).card : ℝ) + (P.card : ℝ) = (R.card : ℝ) := by exact_mod_cast hc
      have hcut := (Finset.card_le_card (crossing_insert_subset tail head R P blocks)).trans
        (Finset.card_union_le _ _)
      calc
        ((crossing tail head R (insert P blocks)).card : ℝ) ≤
          (boundary tail head R P).card + ((crossing tail head (R \ P) blocks).card : ℝ) := by
            exact_mod_cast hcut
        _ ≤ ε * P.card + ε * (R \ P).card := add_le_add hP.2.2.2.2 hbudget
        _ = ε * R.card := by rw [← mul_add, add_comm, hcast]

theorem Peeling.prependRound {tail head : E → V} {K : ℕ} {ε : ℝ}
    (chosen : Finset (Finset V)) (R : Finset V) {blocks : Finset (Finset V)}
    (hdisj : (chosen : Set (Finset V)).PairwiseDisjoint id)
    (hc : ∀ P ∈ chosen, Candidate tail head K ε R P)
    (hrest : Peeling tail head K ε (R \ chosen.biUnion id) blocks) :
    Peeling tail head K ε R (chosen ∪ blocks) := by
  classical
  induction chosen using Finset.induction_on generalizing R with
  | empty => simpa using hrest
  | @insert P chosen hnot ih =>
    have hP := hc P (Finset.mem_insert_self ..)
    have hpair : (chosen : Set (Finset V)).PairwiseDisjoint id := by
      intro Q hQ T hT hne
      exact hdisj (Finset.mem_insert_of_mem hQ) (Finset.mem_insert_of_mem hT) hne
    have hnext : ∀ Q ∈ chosen, Candidate tail head K ε (R \ P) Q := by
      intro Q hQ
      have hQ' := hc Q (Finset.mem_insert_of_mem hQ)
      apply hQ'.shrink Finset.sdiff_subset
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hQ'.2.1 hx, ?_⟩
      have hd : Disjoint Q P := hdisj (Finset.mem_insert_of_mem hQ)
        (Finset.mem_insert_self ..) (fun h => hnot (h ▸ hQ))
      exact Finset.disjoint_left.mp hd hx
    have hrem : (R \ P) \ chosen.biUnion id = R \ (insert P chosen).biUnion id := by
      ext x
      simp only [Finset.biUnion_insert, id_eq, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [← hrem] at hrest
    rw [Finset.insert_union]
    exact .cons hP (ih _ hpair hnext hrest)

theorem canonical_peeling (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)
    (vertices : Finset V) (hc : ∀ R ⊆ vertices, R.Nonempty → ∃ P, Candidate tail head K ε R P)
    {n : ℕ} (hn : vertices.card ≤ n) :
    Peeling tail head K ε vertices (canonicalBlocks key tail head K ε vertices n) := by
  classical
  let C := candidatesOn tail head K ε
  have h : ∀ (m : ℕ) (R : Finset V), R ⊆ vertices → R.card ≤ m →
      Peeling tail head K ε R (canonicalBlocks key tail head K ε R m) := by
    intro m
    induction m with
    | zero =>
      intro R _ hcard
      have he : R = ∅ := Finset.card_eq_zero.mp (by omega)
      subst R
      exact .empty
    | succ m ih =>
      intro R hsub hcard
      let selectedR := roundSelected key C R
      let nextR := nextRemaining key C R
      have hsel : ∀ P ∈ selectedR, Candidate tail head K ε R P :=
        fun _ hp => mem_candidatesOn.mp ((mem_selected key).mp hp).1
      have hnext : nextR ⊆ R := Finset.sdiff_subset
      have hcard' : nextR.card ≤ m := by
        rcases R.eq_empty_or_nonempty with rfl | hnR
        · simp [nextR, nextRemaining]
        obtain ⟨P, hp⟩ := hc R hsub hnR
        obtain ⟨Q, hQ⟩ := selected_nonempty key (show (C R).Nonempty from ⟨P, mem_candidatesOn.mpr hp⟩)
        have hstrict : nextR ⊂ R := by
          refine Finset.sdiff_ssubset ?_ ?_
          · intro x hx
            obtain ⟨T, hT, hxt⟩ := Finset.mem_biUnion.mp hx
            exact (hsel _ hT).2.1 hxt
          · obtain ⟨x, hx⟩ := (hsel _ hQ).1
            exact ⟨x, Finset.mem_biUnion.mpr ⟨Q, hQ, hx⟩⟩
        have := Finset.card_lt_card hstrict
        omega
      exact Peeling.prependRound selectedR R (fun _ hP _ hQ hne => selected_disjoint key hP hQ hne)
        hsel (ih nextR (hnext.trans hsub) hcard')
  exact h n vertices (Finset.Subset.refl _) hn

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

theorem distanceChecks_dist {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    DistanceChecks G r (fun v => G.dist v r) := by
  refine ⟨fun v => hG.dist_eq_zero_iff, ?_, ?_⟩
  · intro v w hvw
    simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hvw, add_comm] using
      hG.dist_triangle (u := v) (v := w) (w := r)
  · intro v hne
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons e p =>
      exact ⟨_, e, (G.dist_le p).trans_lt (by simp [← hp])⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

open PlanarPatch

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem exists_full_view_encoding {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Nonempty (PortGraph.PortView (BaseAlphabet N) (2*K+2) ↪
      (Fin ((80 * 5^(2*K+2)) * Nat.clog 2 (2*N)) → Bool)) :=
  PortGraph.PortView.exists_bitEncoding (2*K+2) hN (baseAlphabet_card_le hN)

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open scoped Classical

variable {V E : Type*} (G : PortGraph V E)

variable (portNum : (v : V) → G.Port v → ℕ)
  (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
  (hd : DistanceChecks (underlying G.tail G.head) r d)

theorem eq_canonicalParentPort (v : V) (hv : v ≠ r) (p : G.Port v)
    (hp : IsParentPort G portNum d v p) : p = canonicalParentPort G portNum hinj hd v hv :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.2 p hp

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem existsUnique_subtreeTotals (r : V) (parent : V → V) (depth weight : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! total, SubtreeTotals r parent weight total := by
  let rank (v : V) := (∑ w, depth w) - depth v
  have less {v w : V} (hw : w ∈ treeChildren r parent v) : rank w < rank v := by
    obtain ⟨hne, he⟩ := (mem_filter.mp hw).2
    have hlt := hdepth w hne
    rw [he] at hlt
    have hle : depth w ≤ ∑ x, depth x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
    dsimp [rank]
    omega
  let wf := (measure rank).wf
  let total : V → ℕ := wf.fix fun v ih =>
    weight v + ∑ w : treeChildren r parent v, ih w.val (less w.property)
  have ht : SubtreeTotals r parent weight total := by
    intro v
    dsimp only [total]
    rw [WellFounded.fix_eq]
    exact congrArg (weight v + ·) (sum_coe_sort _ _)
  refine ⟨total, ht, fun t ht' => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    rw [ht' v, ht v]
    exact congrArg (weight v + ·) (sum_congr rfl (fun _ h => ih _ (less h)))

theorem existsUnique_preorderNames (r : V) (parent : V → V) (depth slot size : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! name, PreorderNames r parent slot size name := by
  let offset (w : V) := ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u
  let wf := (measure depth).wf
  let name : V → ℕ := wf.fix fun v ih =>
    if h : v = r then 1 else ih (parent v) (hdepth v h) + 1 + offset v
  have eqn (v : V) : name v = if v = r then 1 else name (parent v) + 1 + offset v := by
    dsimp only [name]
    rw [WellFounded.fix_eq]
    split <;> simp_all
  have hn : PreorderNames r parent slot size name :=
    ⟨by simpa using eqn r, fun w hw => by simpa [hw, offset] using eqn w⟩
  refine ⟨name, hn, fun f hf => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · subst v; exact hf.1.trans hn.1.symm
    rw [hf.2 v hv, hn.2 v hv, ih (parent v) (hdepth v hv)]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} (G : PortGraph V E) (r : V)

variable [Fintype V] [DecidableEq V]
variable (portNum : (v : V) → G.Port v → ℕ) (hinj : ∀ v, Function.Injective (portNum v))

theorem existsUnique_treeNameRecord (hconn : G.ConnectedFrom r) :
    ∃! rec, TreeNameChecks G r portNum hinj rec := by
  let d := fun v => (underlying G.tail G.head).dist v r
  have hd : DistanceChecks (underlying G.tail G.head) r d :=
    distanceChecks_dist (underlying_connected_of_connectedFrom G r hconn) r
  let parent := canonicalParent G portNum hinj hd
  let slot := canonicalSiblingSlot G portNum hinj hd
  have hdepth (v : V) (hv : v ≠ r) : d (parent v) < d v := canonicalParent_depth_lt _ _ _ _ v hv
  obtain ⟨size, hs, hsu⟩ := existsUnique_subtreeTotals r parent d (fun _ => 1) hdepth
  obtain ⟨name, hn, hnu⟩ := existsUnique_preorderNames r parent d slot size hdepth
  refine ⟨⟨d, size, name⟩, ⟨hd, hs, hn⟩, ?_⟩
  rintro ⟨d', size', name'⟩ ⟨h₁, h₂, h₃⟩
  obtain rfl : d' = d := h₁.eq_dist
  obtain rfl : size' = size := hsu _ h₂
  obtain rfl : name' = name := hnu _ h₃
  rfl

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

theorem card_incidentEdges_le_ports (G : PortGraph V E) (v : V) :
    (incidentEdges G.tail G.head v).card ≤ Fintype.card (G.Port v) := by
  let port (e : incidentEdges G.tail G.head v) : G.Port v :=
    if h : G.tail e = v then ⟨(e, false), h⟩
    else ⟨(e, true), ((mem_filter.mp e.property).2).resolve_left h⟩
  have hport (e : incidentEdges G.tail G.head v) : (port e).val.1 = e.val := by
    dsimp [port]
    split <;> rfl
  simpa using Fintype.card_le_of_injective port (fun e f hef =>
    Subtype.ext ((hport e).symm.trans ((congrArg (fun p : G.Port v => p.val.1) hef).trans (hport f))))

omit [Fintype E] in

theorem edgeClosed_of_adj (tail head : E → V) (S P : Finset V)
    (hclosed : ∀ x ∈ P, ∀ y ∈ S, (underlying tail head).Adj x y → y ∈ P) :
    EdgeClosed tail head S P := by
  intro e ht hh
  by_cases he : tail e = head e
  · rw [he]
  have hadj : (underlying tail head).Adj (tail e) (head e) :=
    ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => hclosed _ h _ hh hadj, fun h => hclosed _ h _ ht hadj.symm⟩

theorem sum_boundary_le_deleted (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (Δ : ℕ)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ Δ) :
    ∑ P ∈ blocks, (boundary tail head R P).card ≤ Δ * D.card := by
  classical
  have hsurv {P : Finset V} (hP : P ∈ blocks) : P ⊆ R \ D := by
    rw [← hcover]
    exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
  have hcross {P : Finset V} (hP : P ∈ blocks) {e : E} (he : e ∈ boundary tail head R P) :
      (tail e ∈ P ∧ head e ∈ D) ∨ (head e ∈ P ∧ tail e ∈ D) := by
    simp only [boundary, mem_filter, mem_univ, true_and, mem_sdiff] at he
    obtain ⟨ht, hr, hn⟩ | ⟨hh, hr, hn⟩ := he
    · refine Or.inl ⟨ht, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (hsurv hP ht) (mem_sdiff.mpr ⟨hr, hd⟩)).mp ht
    · refine Or.inr ⟨hh, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (mem_sdiff.mpr ⟨hr, hd⟩) (hsurv hP hh)).mpr hh
  have hdist : (blocks : Set (Finset V)).PairwiseDisjoint (boundary tail head R) := by
    intro P hP Q hQ hne
    have hpq := disjoint_left.mp (hdisj hP hQ hne)
    apply disjoint_left.mpr
    intro e he he'
    rcases hcross hP he with ⟨ht, hd⟩ | ⟨hh, hd⟩ <;>
      rcases hcross hQ he' with ⟨ht', hd'⟩ | ⟨hh', hd'⟩
    · exact hpq ht ht'
    · exact (mem_sdiff.mp (hsurv hQ hh')).2 hd
    · exact (mem_sdiff.mp (hsurv hQ ht')).2 hd
    · exact hpq hh hh'
  have hsub : blocks.biUnion (boundary tail head R) ⊆ D.biUnion (incidentEdges tail head) := by
    intro e he
    obtain ⟨P, hP, he'⟩ := mem_biUnion.mp he
    rcases hcross hP he' with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact mem_biUnion.mpr ⟨head e, hd, by simp [incidentEdges]⟩
    · exact mem_biUnion.mpr ⟨tail e, hd, by simp [incidentEdges]⟩
  rw [← card_biUnion hdist, Nat.mul_comm]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hdeg)

theorem exists_candidate_of_deletions (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (K : ℕ) (ε : ℝ) (hsurv : (R \ D).Nonempty)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hblock : ∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ 4)
    (hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card) :
    ∃ P ∈ blocks, Candidate tail head K ε R P := by
  classical
  have hbound := sum_boundary_le_deleted tail head R D blocks 4 hcover hdisj hclosed hdeg
  have hsum : ∑ P ∈ blocks, P.card = (R \ D).card := by
    simpa only [id_eq, ← hcover] using (card_biUnion hdisj).symm
  have hb : blocks.Nonempty := by
    obtain ⟨v, hv⟩ := hsurv
    rw [← hcover] at hv
    obtain ⟨P, hP, _⟩ := mem_biUnion.mp hv
    exact ⟨P, hP⟩
  by_contra! hbad
  have hlarge (P : Finset V) (hP : P ∈ blocks) : ε * P.card < (boundary tail head R P).card := by
    have hsub : P ⊆ R \ D := by
      rw [← hcover]
      exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
    obtain ⟨hne, hconn, hsize⟩ := hblock P hP
    exact lt_of_not_ge fun h => hbad P hP ⟨hne, hsub.trans sdiff_subset, hconn, hsize, h⟩
  have ht := sum_lt_sum_of_nonempty hb hlarge
  rw [← mul_sum, ← Nat.cast_sum, hsum, ← Nat.cast_sum] at ht
  have hn : ((∑ P ∈ blocks, (boundary tail head R P).card : ℕ) : ℝ) ≤ 4 * D.card := by
    exact_mod_cast hbound
  exact (not_lt_of_ge (hn.trans hbudget)) ht

theorem budget_of_deletion_fraction {R D : Finset V} {ε : ℝ}
    (hR : R.Nonempty) (hD : D ⊆ R) (hε : 0 ≤ ε)
    (hsmall : (D.card : ℝ) ≤ ε / (4 + ε) * R.card) :
    (R \ D).Nonempty ∧ 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
  have hden : 0 < 4 + ε := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hsmall
  have hcard : ((R \ D).card : ℝ) + D.card = R.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hD
  have hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
    rw [← hcard, mul_add] at hsmall
    linarith only [hsmall]
  refine ⟨?_, hbudget⟩
  by_contra he
  have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
  rw [hz, Nat.cast_zero, mul_zero] at hbudget
  have hpos : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
  rw [hz, Nat.cast_zero, zero_add] at hcard
  linarith

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

universe u

variable {V : Type*} [DecidableEq V]

theorem componentPieces_exists (G : SimpleGraph V) (T : Finset V) :
    ∃ blocks, ComponentPieces G T blocks := by
  classical
  let H := G.induce (T : Set V)
  let part (c : H.ConnectedComponent) := T.filter (fun x => ∃ h : x ∈ T, H.connectedComponentMk ⟨x, h⟩ = c)
  have hpart (c : H.ConnectedComponent) (x : V) : x ∈ part c ↔ ∃ h : x ∈ T, H.connectedComponentMk ⟨x, h⟩ = c := by
    simp only [part, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun ⟨hx, _⟩ => hx
  let blocks := T.attach.image (fun x => part (H.connectedComponentMk x))
  have get {P} (hP : P ∈ blocks) : ∃ c, P = part c := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨_, rfl⟩
  refine ⟨blocks, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro P hP x hx
    obtain ⟨c, rfl⟩ := get hP
    exact ((hpart c x).mp hx).choose
  · intro x hx
    let v : T := ⟨x, hx⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ v), (hpart _ x).mpr ⟨hx, rfl⟩⟩
  · intro P hP Q hQ hne
    obtain ⟨c, rfl⟩ := get hP
    obtain ⟨d, rfl⟩ := get hQ
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_, hc⟩ := (hpart c x).mp hx
    obtain ⟨_, hd⟩ := (hpart d x).mp hy
    exact hne (congrArg part (hc.symm.trans hd))
  · intro P hP x hx y hy hxy
    obtain ⟨c, rfl⟩ := get hP
    obtain ⟨ht, hc⟩ := (hpart c x).mp hx
    exact (hpart c y).mpr ⟨hy, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show H.Adj ⟨x, ht⟩ ⟨y, hy⟩ from hxy)).symm.trans hc⟩
  · intro P hP
    obtain ⟨c, rfl⟩ := get hP
    let e : c.toSimpleGraph ≃g G.induce (part c : Set V) := {
      toFun := fun x => ⟨x.1.1, (hpart _ _).mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, ((hpart _ _).mp x.2).choose⟩, ((hpart _ _).mp x.2).choose_spec⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp c.connected_toSimpleGraph

private theorem ComponentPieces.sum_card_le {G : SimpleGraph V} {T : Finset V} {B : Finset (Finset V)}
    (h : ComponentPieces G T B) : ∑ P ∈ B, P.card ≤ T.card := by
  classical
  calc
    ∑ P ∈ B, P.card = (B.biUnion id).card := (Finset.card_biUnion h.disjoint).symm
    _ ≤ T.card := Finset.card_le_card (by simpa [Finset.biUnion_subset_iff_forall_subset] using h.subset)

private theorem ComponentPieces.glue {G : SimpleGraph V} {S A : Finset V} {B : Finset (Finset V)}
    (hB : ComponentPieces G (S \ A) B) (d : Finset V → Finset V)
    (p : Finset V → Finset (Finset V)) (hd : ∀ Q ∈ B, d Q ⊆ Q)
    (hp : ∀ Q ∈ B, ComponentPieces G (Q \ d Q) (p Q)) :
    ComponentPieces G (S \ (A ∪ B.biUnion d)) (B.biUnion p) := by
  classical
  have uniq {Q R : Finset V} (hQ : Q ∈ B) (hR : R ∈ B) {x} (hx : x ∈ Q) (hy : x ∈ R) : Q = R := by
    by_contra hne
    exact Finset.disjoint_left.mp (hB.disjoint hQ hR hne) hx hy
  have local_mem {Q : Finset V} (hQ : Q ∈ B) {x} (hx : x ∈ Q) :
      x ∈ S \ (A ∪ B.biUnion d) ↔ x ∈ Q \ d Q := by
    constructor
    · intro h
      exact Finset.mem_sdiff.mpr ⟨hx, fun hxd => (Finset.mem_sdiff.mp h).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQ, hxd⟩))⟩
    · intro h
      obtain ⟨hS, hA⟩ := Finset.mem_sdiff.mp (hB.subset Q hQ hx)
      refine Finset.mem_sdiff.mpr ⟨hS, ?_⟩
      intro ha
      rcases Finset.mem_union.mp ha with ha | hD
      · exact hA ha
      · obtain ⟨R, hR, hxR⟩ := Finset.mem_biUnion.mp hD
        obtain rfl := uniq hQ hR hx (hd R hR hxR)
        exact (Finset.mem_sdiff.mp h).2 hxR
  have survivor {x} (hx : x ∈ S \ (A ∪ B.biUnion d)) : x ∈ S \ A :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P hP x hx
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    have h := (hp Q hQ).subset P hPQ hx
    exact (local_mem hQ (Finset.mem_sdiff.mp h).1).mpr h
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hB.cover x (survivor hx)
    obtain ⟨P, hP, hxP⟩ := (hp Q hQ).cover x ((local_mem hQ hxQ).mp hx)
    exact ⟨P, Finset.mem_biUnion.mpr ⟨Q, hQ, hP⟩, hxP⟩
  · intro P hP R hR hne
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨U, hU, hRU⟩ := Finset.mem_biUnion.mp hR
    apply Finset.disjoint_left.mpr
    intro x hxP hxR
    obtain rfl := uniq hQ hU (Finset.mem_sdiff.mp ((hp Q hQ).subset P hPQ hxP)).1
      (Finset.mem_sdiff.mp ((hp U hU).subset R hRU hxR)).1
    exact Finset.disjoint_left.mp ((hp Q hQ).disjoint hPQ hRU hne) hxP hxR
  · intro P hP x hx y hy hxy
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    have hxQ := (Finset.mem_sdiff.mp ((hp Q hQ).subset P hPQ hx)).1
    have hyQ := hB.closed Q hQ x hxQ y (survivor hy) hxy
    exact (hp Q hQ).closed P hPQ x hx y ((local_mem hQ hyQ).mp hy) hxy
  · intro P hP
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    exact (hp Q hQ).connected P hPQ

theorem exists_smallPieces_of_balancedSeparators (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (S : Finset V), BalancedSeparators G S c →
      ∃ D ⊆ S, ∃ blocks, ComponentPieces G (S \ D) blocks ∧ (∀ P ∈ blocks, P.card ≤ K) ∧
        (D.card : ℝ) ≤ ε * S.card := by
  classical
  obtain ⟨b, hb⟩ := exists_nat_gt (max 1 (6 * c / ε))
  have hb1 : (1 : ℝ) ≤ b := (le_max_left _ _).trans hb.le
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans_le hb1
  have hbound : 6 * c / b ≤ ε := by
    apply (div_le_iff₀ hb0).mpr
    have := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hb.le)
    linarith
  refine ⟨b ^ 2, fun V _ G S hsep => ?_⟩
  
  
  let t (r : ℕ) := (b : ℝ) * (6 / 5 : ℝ) ^ r
  let charge (r : ℕ) := 6 * c / b - 6 * c / t r
  have tpos (r) : 0 < t r := by dsimp [t] <;> positivity
  have tnext (r) : t (r + 1) = t r * (6 / 5) := by simp [t, pow_succ, mul_assoc]
  have hstep (r) : charge (r + 1) = charge r + c / t r := by
    simp only [charge, tnext]
    field_simp
    ring
  have cpos (r) : 0 ≤ charge r := by
    induction r with
    | zero => simp [charge, t]
    | succ r ih => rw [hstep]; exact add_nonneg ih (div_nonneg hc (tpos r).le)
  have aux (r : ℕ) : ∀ T ⊆ S, (T.card : ℝ) ≤ t r ^ 2 →
      ∃ D ⊆ T, ∃ blocks, ComponentPieces G (T \ D) blocks ∧ (∀ P ∈ blocks, P.card ≤ b ^ 2) ∧
        (D.card : ℝ) ≤ charge r * T.card := by
    induction r with
    | zero =>
      intro T hTS ht
      obtain ⟨blocks, hp⟩ := componentPieces_exists G T
      have ht' : T.card ≤ b ^ 2 := by
        simp [t] at ht
        exact_mod_cast ht
      exact ⟨∅, Finset.empty_subset _, blocks, by simpa using hp,
        fun P hP => (Finset.card_le_card (hp.subset P hP)).trans ht', by simp [charge, t]⟩
    | succ r ih =>
      intro T hTS ht
      by_cases hsmall : (T.card : ℝ) ≤ t r ^ 2
      · obtain ⟨D, hd, blocks, hp, hsz, hcost⟩ := ih T hTS hsmall
        refine ⟨D, hd, blocks, hp, hsz, hcost.trans ?_⟩
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hstep]
        exact le_add_of_nonneg_right (div_nonneg hc (tpos r).le)
      have hlarge := lt_of_not_ge hsmall
      have hnonempty : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast (lt_of_le_of_lt (sq_nonneg _) hlarge))
      obtain ⟨A, hAT, B, hB, hA, hsize⟩ := hsep T hTS hnonempty
      have sub (Q) (hQ : Q ∈ B) : Q ⊆ T := (hB.subset Q hQ).trans Finset.sdiff_subset
      have child (Q) (hQ : Q ∈ B) : (Q.card : ℝ) ≤ t r ^ 2 := by
        have hs : 3 * (Q.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hsize Q hQ
        rw [tnext] at ht
        nlinarith [sq_nonneg (t r)]
      choose d hd p hp hsz hcost using fun Q hQ => ih Q ((sub Q hQ).trans hTS) (child Q hQ)
      
      let d' (Q : Finset V) := if h : Q ∈ B then d Q h else ∅
      let p' (Q : Finset V) := if h : Q ∈ B then p Q h else ∅
      have hd' (Q) (hQ : Q ∈ B) : d' Q ⊆ Q := by simpa [d', hQ] using hd Q hQ
      have hp' (Q) (hQ : Q ∈ B) : ComponentPieces G (Q \ d' Q) (p' Q) := by
        simpa [d', p', hQ] using hp Q hQ
      have hsum : (∑ Q ∈ B, ((d' Q).card : ℝ)) ≤ charge r * T.card := by
        calc
          _ ≤ ∑ Q ∈ B, charge r * Q.card := Finset.sum_le_sum fun Q hQ => by
            simpa [d', hQ] using hcost Q hQ
          _ = charge r * ∑ Q ∈ B, (Q.card : ℝ) := (Finset.mul_sum ..).symm
          _ ≤ charge r * T.card := by
            apply mul_le_mul_of_nonneg_left _ (cpos r)
            exact_mod_cast hB.sum_card_le.trans (Finset.card_le_card Finset.sdiff_subset)
      have hsqrt := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T.card)
      have hroot : t r ≤ Real.sqrt T.card := by nlinarith [Real.sqrt_nonneg T.card, tpos r]
      have hsepCost : (A.card : ℝ) ≤ (c / t r) * T.card := by
        apply hA.trans
        calc
          c * Real.sqrt T.card = (c / t r) * (t r * Real.sqrt T.card) := by field_simp [(tpos r).ne']
          _ ≤ (c / t r) * T.card := by
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hc (tpos r).le)
            nlinarith [mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg T.card)]
      refine ⟨A ∪ B.biUnion d', Finset.union_subset hAT ?_, B.biUnion p', hB.glue d' p' hd' hp', ?_, ?_⟩
      · exact Finset.biUnion_subset_iff_forall_subset.mpr (fun Q hQ => (hd' Q hQ).trans (sub Q hQ))
      · intro P hP
        obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
        exact hsz Q hQ P (by simpa [p', hQ] using hPQ)
      · calc
          ((A ∪ B.biUnion d').card : ℝ) ≤ A.card + ∑ Q ∈ B, ((d' Q).card : ℝ) := by
            exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
          _ ≤ (c / t r) * T.card + charge r * T.card := add_le_add hsepCost hsum
          _ = charge (r + 1) * T.card := by rw [hstep]; ring
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (S.card : ℝ) (by norm_num : (1 : ℝ) < 6 / 5)
  have hone : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have ht1 : 1 ≤ t r := one_le_mul_of_one_le_of_one_le hb1 hone
  have ht : (S.card : ℝ) ≤ t r ^ 2 := by
    have := mul_le_mul_of_nonneg_right hb1 (le_trans zero_le_one hone)
    change (1 : ℝ) * _ ≤ t r at this
    nlinarith
  obtain ⟨D, hd, blocks, hp, hsz, hcost⟩ := aux r S (Finset.Subset.refl _) ht
  refine ⟨D, hd, blocks, hp, hsz, hcost.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  exact (sub_le_self _ (div_nonneg (by positivity) (tpos r).le)).trans hbound

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open HyperbolicObstruction.PictureSwitch
open SpectralBooks.PlanarPatch

variable {V E : Type*} (G : PortGraph V E)

namespace Rotation

variable {G} (ρ : G.Rotation)

variable [DecidableEq E] [Fintype E] [DecidableEq V]

theorem balancedSeparators (hc : (underlying G.tail G.head).Connected)
    (hg : ρ.picture.GenusZero) (S : Finset V) :
    BalancedSeparators (underlying G.tail G.head) S 11 := by
  classical
  intro T _ hn
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine ⟨T, Finset.Subset.refl _, ∅, ?_, ?_, ?_⟩
    · rw [Finset.sdiff_self]
      exact ⟨by simp, by simp, by simp, by simp, by simp⟩
    · have hcard : T.card = 1 := by
        have hle := Finset.card_le_one_of_subsingleton T
        have hpos := Finset.card_pos.mpr hn
        omega
      rw [hcard]
      norm_num
    · simp
  | inr h =>
    let hp := ports_nonempty hc.preconnected
    obtain ⟨D, hD, hcost, hparts⟩ := HyperbolicObstruction.PlanarRecursion.component_separator_pullback
      _ _ (ρ.graphHom hp) (ρ.vertexCycle_injective hp) 11 (ρ.picture.genusZero_component_separator hg) T
    obtain ⟨blocks, hblocks⟩ := componentPieces_exists (underlying G.tail G.head) (T \ D)
    refine ⟨D, hD, blocks, hblocks, ?_, ?_⟩
    · calc
        (D.card : ℝ) ≤ 11 * (Nat.sqrt T.card : ℝ) := by exact_mod_cast hcost
        _ ≤ 11 * Real.sqrt T.card := by gcongr; exact Real.nat_sqrt_le_real_sqrt
    · intro P hP
      have hp := hblocks.subset P hP
      have hh := hparts P (hp.trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hp hv)).2) (hblocks.connected P hP).preconnected
      omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

theorem namedPortOrder_lt (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) (a b : E × Bool) :
    letI := G.namedPortOrder key num
    a < b ↔ key (G.vertex a.1 a.2) < key (G.vertex b.1 b.2) ∨
      (key (G.vertex a.1 a.2) = key (G.vertex b.1 b.2) ∧ num _ ⟨a, rfl⟩ < num _ ⟨b, rfl⟩) :=
  Prod.Lex.toLex_lt_toLex

namespace Rotation

open Equiv HyperbolicObstruction.PictureSwitch PlanarPatch

variable {G} (ρ : G.Rotation)

variable [DecidableEq E] [Fintype E]

omit [DecidableEq E] [Fintype E] in

theorem vertexCycle_bijective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Bijective (ρ.vertexCycle hp) := by
  refine ⟨ρ.vertexCycle_injective hp, ?_⟩
  intro a
  induction a using Quotient.inductionOn with
  | h p => exact ⟨G.vertex p.1 p.2, ρ.vertexCycle_port hp p⟩

variable [Fintype V]

theorem picture_vertex_count (hp : ∀ v, Nonempty (G.Port v)) :
    cycles ρ.picture.vertex = (Fintype.card V : ℤ) := by
  rw [cycles_eq_card_classes]
  have he := Nat.card_congr (Equiv.ofBijective (ρ.vertexCycle hp) (ρ.vertexCycle_bijective hp))
  exact_mod_cast he.symm.trans Nat.card_eq_fintype_card

omit [DecidableEq E] [Fintype E] in
private theorem isolated_vertex_card [IsEmpty E] (hc : (underlying G.tail G.head).Connected) :
    Fintype.card V = 1 := by
  have hg : underlying G.tail G.head = ⊥ := by
    ext v w
    simp [underlying]
  rw [hg] at hc
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_eq_one_iff_unique.mpr (SimpleGraph.connected_bot_iff.mp hc)

omit [Fintype V] in
private theorem picture_genusZero_of_no_edges [IsEmpty E] : ρ.picture.GenusZero := by
  simp [PictureMap.GenusZero, PictureMap.euler, cycles_eq_card_classes]

theorem certifiedEuler_iff_genusZero [LinearOrder (E × Bool)]
    (hc : (underlying G.tail G.head).Connected) {record : (E × Bool) → (E × Bool) × ℕ}
    (h : PlanarFace.Valid ρ.picture.face record) :
    (Fintype.card V : ℤ) - Fintype.card E + PlanarFace.faceCount record = 2 ↔ ρ.picture.GenusZero := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
    rw [isolated_vertex_card hc]
    simp [PlanarFace.faceCount_dartless, ρ.picture_genusZero_of_no_edges]
  | inr hE =>
    have hcounts := ρ.picture_vertex_count (nonempty_ports_of_connected hc)
    have hfaces := PlanarFace.faceCount_eq_cycles h
    rw [hfaces, ← hcounts, PictureMap.GenusZero, PictureMap.euler, ρ.picture_component_card hc]
    simp only [cycles_eq_card_classes, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.choicesEquivClass_apply _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace UniformDecorations

open PortGraph

theorem card_mapType : Fintype.card MapType = 62 := by
  let e : MapType ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool)) :=
    ⟨fun t => ⟨t.degree, t.root, t.direction⟩, fun ⟨n,r,f⟩ => ⟨n,r,f⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.card_prod, Fin.sum_univ_succ]

theorem tagWidth_eq : tagWidth = 8 := by
  let e : Tag ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool) × Fin n.val) :=
    ⟨fun ⟨t,i⟩ => ⟨t.degree,t.root,t.direction,i⟩, fun ⟨n,r,f,i⟩ => ⟨⟨n,r,f⟩,i⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc : Fintype.card Tag = 196 := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp [Fintype.card_prod, Fin.sum_univ_succ]
  unfold tagWidth
  rw [hc]
  decide

theorem width_eq (s h : ℕ) : width s h = s + 2*h + 16 := by
  rw [width, tagWidth_eq]

private theorem encodeTag_injective : Function.Injective encodeTag := by
  intro t u ht
  apply (Fintype.equivFin Tag).injective
  exact Fin.castLE_injective _ ht

@[simp] private theorem readEnd_writeEnd {h : ℕ} (t : Bits h × Tag) :
    readEnd (writeEnd t) = t := by
  simp [readEnd, writeEnd, Function.leftInverse_invFun encodeTag_injective t.2]

namespace Spec

variable {K : Type*} {s h : ℕ} (S : Spec K s h)

variable {V E : Type*} {G : PortGraph V E} (M : View G)

private theorem atSlot_port {α : Type*} (a : E → α) {v : V} (p : G.Port v) :
    atSlot M a v (M.slot v p) = a p.val.1 := by simp [atSlot]

private theorem endpoint_port (d : V → Bits h) (v : V) (p : G.Port v) :
    M.endpoint d p.val.1 p.val.2 = (d v, ⟨M.typeAt v, M.slot v p⟩) := by
  rcases p with ⟨⟨e,b⟩, rfl⟩
  rfl

private theorem all_pass (d : V → Bits h) (a : E → Record s h) :
    (∀ v, S.pass (M.typeAt v) (d v) (atSlot M a v)) ↔
      (∀ e, (a e).2 = headers M d e) ∧ S.Valid M d := by
  constructor
  · intro ok
    have ownEnd (e : E) (b : Bool) :
        own b (a e).2 = writeEnd (M.endpoint d e b) := by
      let p : G.Port (G.vertex e b) := ⟨(e,b),rfl⟩
      have hp := ((ok _).2 (M.slot _ p)).1
      rwa [M.direction_slot, atSlot_port] at hp
    have hh (e : E) : (a e).2 = headers M d e :=
      Prod.ext (ownEnd e false) (ownEnd e true)
    refine ⟨hh, fun v => (ok v).1, fun e => ?_⟩
    let p : G.Port (G.vertex e false) := ⟨(e,false),rfl⟩
    have hp := ((ok _).2 (M.slot _ p)).2
    rw [M.direction_slot, atSlot_port] at hp
    have he := hp rfl
    change S.edgeOK (readEnd (a e).2.1) (readEnd (a e).2.2) at he
    simpa only [hh, headers, readEnd_writeEnd] using he
  · rintro ⟨hh,hv,he⟩ v
    refine ⟨hv v, fun i => ?_⟩
    obtain ⟨p, rfl⟩ := (M.slot v).surjective i
    rw [M.direction_slot, atSlot_port, hh]
    constructor
    · rw [← endpoint_port M d v p]
      cases hb : p.val.2 <;> rfl
    · intro _
      simpa only [headers, readEnd_writeEnd] using he p.val.1

variable [CommSemiring K] [Fintype V] [Fintype E]

theorem contraction_compiled :
    G.contraction (A := fun _ => Bits (width s h)) (M.localize S.compiled) =
      ∑ d : V → Bits h, if S.Valid M d then S.decoratedContraction M d else 0 := by
  unfold PortGraph.contraction View.localize compiled
  simp_rw [Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let unpack (a : E → Bits (width s h)) (e : E) := (pack s h).symm (a e)
  change (∑ a : E → Bits (width s h),
    if ∀ v, S.pass _ (d v) (atSlot M (unpack a) v) then
      ∏ v, S.tensor _ (d v) (fun i => (atSlot M (unpack a) v i).1) else 0) = _
  simp_rw [S.all_pass]
  by_cases hv : S.Valid M d
  · simp only [hv, and_true, ite_true, if_true]
    symm
    let encode (a : E → Bits s) (e : E) := pack s h (a e, headers M d e)
    apply Fintype.sum_of_injective encode
    · apply Function.LeftInverse.injective (g := fun a e => (unpack a e).1)
      intro a
      funext e
      simp [unpack, encode]
    · intro a ha
      apply ite_eq_right
      intro hh
      apply ha
      refine ⟨fun e => (unpack a e).1, funext fun e => ?_⟩
      apply (pack s h).symm.injective
      simpa only [encode, Equiv.symm_apply_apply] using
        (Prod.ext rfl (hh e).symm : ((unpack a e).1, headers M d e) = unpack a e)
    · intro a
      simp [unpack, encode, atSlot, PortGraph.atVertex]
  · simp [hv]

theorem compiled_hasFormula {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x))
    (θ : MapType) (a : Fin θ.degree.val → Bits (width s h)) :
    PlanarPatch.HasFormula ((2^h+1)*W) (P.compiled θ a) := by
  apply PlanarPatch.HasFormula.finSum hW
  intro d
  dsimp only
  split
  · exact ht ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hW

theorem compile_family {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x)) :
    ∃ p : Arithmetic.RecursiveBlock.Family F I (Address (width s h)),
      (∀ j, familyPolynomial p j = P.compiled j.1 j.2) ∧
      p.cost ≤ Fintype.card (Address (width s h)) * ((2^h+1)*W) := by
  choose E hE hC using fun j : Address (width s h) => P.compiled_hasFormula hW ht j.1 j.2
  refine ⟨.expressions E, fun j => (familyPolynomial_expressions E j).trans (hE j), ?_⟩
  rw [Arithmetic.RecursiveBlock.Family.cost_expressions]
  calc
    _ ≤ ∑ _ : Address (width s h), (2^h+1)*W :=
      Finset.sum_le_sum fun j _ => (Nat.le_succ _).trans (hC j)
    _ = _ := by simp

end Spec

theorem card_address_le (w : ℕ) :
    Fintype.card (Address w) ≤ Fintype.card MapType * 2^(4*w) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : MapType, 2^(4*w) := by
      apply Finset.sum_le_sum
      intro θ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm w]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (by have := θ.degree.isLt; omega))
    _ = _ := by simp

section Maps

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {K : Type*} [CommSemiring K] {w : ℕ}

variable {M : RootedMap V E} {H : RootedMap W D}

theorem classEval_out {N : ℕ} (c : MapClass N) (U : Tables K w) :
    classEval c U = eval c.out.map U := by
  rw [← classEval_mk c.out, Quotient.out_eq]

theorem Spec.Z_compiled {s h : ℕ} (S : Spec K s h) (N : ℕ) :
    Z N (width s h) S.compiled =
      ∑ c : MapClass N, ∑ d, if S.Valid (view c.out.map) d then
        S.decoratedContraction (view c.out.map) d else 0 := by
  apply Finset.sum_congr rfl
  intro c _
  rw [classEval_out]
  convert! S.contraction_compiled (view c.out.map) using 2
  all_goals try with_reducible_and_instances rfl
  ext
  simp

end Maps

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape

open UniformDecorations

variable {K : ℕ} (R : PatchShape K)

theorem total_degree (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} =
      (R.typeAt v).degree.val := by
  simpa only [LocalPorts, Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (R.slotEquiv v)

theorem total_degree_le (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} ≤ 4 :=
  (R.total_degree v).le.trans (Nat.le_of_lt_succ (R.typeAt v).degree.isLt)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}
  (u : R.RecordTerm hc w F)

theorem localTable_hasFormula (v a s) : HasFormula (2^(entryExponent K*(w+1))) (u.localTable v a s) := by
  cases u with
  | direct small =>
    apply (singleCoefficient_hasFormula_bound _ R.toPiece.graph R.toPiece.attach
      (K:=K) (w:=w) (by
        change Fintype.card (Fin R.size.val) ≤ K
        simpa only [Fintype.card_fin] using Nat.le_of_lt_succ R.size.isLt)
      R.total_degree_le (R.oldTable (worldTable F w)) (fun _ _ _ => HasFormula.input _) _ _).mono
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
  | pruned total large t hl _ _ cost =>
    exact t.hasFormula_namedTable _ _ _ _ (Nat.one_le_pow _ _ (by decide)) cost v a s

theorem localTable_stub_lt {v a s} (hn : u.localTable v a s ≠ 0) (p) : (s p).val < 2^w := by
  cases u with
  | direct small =>
    rcases v with ⟨⟩
    change padStubs _ _ ≠ 0 at hn
    by_contra! h
    apply hn
    apply dite_eq_right
    intro all
    exact (all p.val).not_ge h
  | pruned total large t hl _ _ _ => exact t.namedTable_stub_lt _ _ _ _ hn p

theorem openValue_cast (x : R.Stub → Bits w) :
    u.piece.graph.openValue u.piece.attach u.localTable
      (fun s => (x s).castLE (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w))) =
      u.value x := by
  cases u with
  | direct small =>
    exact single_openValue_old _ R.toPiece.graph R.toPiece.attach (R.oldTable (worldTable F w)) _ x
  | pruned total large t hl hb _ _ =>
    exact TrivalentTree.openValue_namedTable _ t _ _ hb _
      (stubNames_complete total t hl).1 (stubNames_complete total t hl).2 x _

theorem openValue_all (x : R.Stub → Bits (8*w)) :
    u.piece.graph.openValue u.piece.attach u.localTable x = padStubs u.value x := by
  by_cases good : ∀ s, (x s).val < 2^w
  · let y (s : R.Stub) : Bits w := ⟨(x s).val,good s⟩
    rw [padStubs, dite_eq_left good]
    exact u.openValue_cast y
  · rw [padStubs, dite_eq_right good]
    obtain ⟨s,hs⟩ := Classical.not_forall.mp good
    unfold openValue
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.prod_eq_zero (Finset.mem_univ (u.piece.attach s))
    by_contra hne
    exact hs (u.localTable_stub_lt hne ⟨s,rfl⟩)

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace DecoratedMaps

open PortGraph
open scoped Classical BigOperators

universe u v

namespace Family

variable {N : ℕ} (L : Family.{u} N)

theorem sum_valid_classes {K : Type*} [AddCommMonoid K] [∀ A, Fintype (L.Label A)]
    (weight : L.Class → K) :
    (∑ c : MapClass N, ∑ a : L.Label c.out, weight (L.classOf ⟨c.out,a⟩)) =
      ∑ x : L.Class, weight x := by
  rw [← Fintype.sum_sigma']
  exact L.choicesEquivClass.sum_comp weight

end Family

open UniformDecorations

variable {K : Type*} {s h : ℕ}

variable [CommSemiring K] (S : Spec K s h)

theorem Z_eq_sum_valid_classes (N : ℕ) :
    Z N (width s h) S.compiled = ∑ q : (validFamily S N).Class, weight S q := by
  rw [S.Z_compiled, ← Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  let incl : (validFamily S N).Label c.out → (Fin c.out.vertexCount.val → Bits h) := Subtype.val
  apply Fintype.sum_of_injective incl Subtype.val_injective
  · intro d hd
    apply ite_eq_right
    exact fun hv => hd ⟨⟨d,hv⟩,rfl⟩
  · intro d
    change S.decoratedContraction (view c.out.map) d.val = _
    simp only [incl, d.property, ite_true, if_true]

end DecoratedMaps

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} {tail head : E → V}

theorem Connected.edist_lt_card {P : Finset V} (hP : Connected tail head P)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    (underlying tail head).edist x y < P.card := by
  classical
  let G := underlying tail head
  obtain ⟨p, hp⟩ := SimpleGraph.Connected.exists_isPath hP ⟨x, hx⟩ ⟨y, hy⟩
  have hlen : p.length < P.card := by simpa using hp.length_lt
  have hdist := SimpleGraph.edist_le (p.map (SimpleGraph.Embedding.induce (G := G) (P : Set V)).toHom)
  rw [SimpleGraph.Walk.length_map] at hdist
  exact lt_of_le_of_lt hdist (by exact_mod_cast hlen)

theorem edist_endpoints_le_one (tail head : E → V) (e : E) :
    (underlying tail head).edist (tail e) (head e) ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : tail e = head e
  · exact Or.inr h
  · exact Or.inl ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩

theorem AgreeOnBall.symm {G : SimpleGraph V} {x : V} {n : ℕ} {R S : Finset V}
    (h : AgreeOnBall G x n R S) : AgreeOnBall G x n S R :=
  fun y hy => (h y hy).symm

private theorem edist_le_add {G : SimpleGraph V} {x y z : V} {a b : ℕ}
    (hxy : G.edist x y ≤ a) (hyz : G.edist y z ≤ b) : G.edist x z ≤ (↑(a+b) : ℕ∞) := by
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add hxy hyz)

variable [DecidableEq V] [Fintype E]

theorem boundary_eq_of_agreeOnBall {x : V} {r : ℕ} {P R S : Finset V}
    (hP : ∀ y ∈ P, (underlying tail head).edist x y ≤ r)
    (h : AgreeOnBall (underlying tail head) x (r+1) R S) :
    boundary tail head R P = boundary tail head S P := by
  ext e
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hd := edist_endpoints_le_one tail head e
  have hrev := hd
  rw [SimpleGraph.edist_comm] at hrev
  have hh (ht : tail e ∈ P) := h (head e) (edist_le_add (b := 1) (hP _ ht) hd)
  have ht (hh : head e ∈ P) := h (tail e) (edist_le_add (b := 1) (hP _ hh) hrev)
  grind

theorem Candidate.of_agreeOnBall {x : V} {K r : ℕ} {ε : ℝ} {P R S : Finset V}
    (hP : Candidate tail head K ε R P)
    (hball : ∀ y ∈ P, (underlying tail head).edist x y ≤ r)
    (h : AgreeOnBall (underlying tail head) x (r+1) R S) :
    Candidate tail head K ε S P := by
  refine ⟨hP.1, ?_, hP.2.2.1, hP.2.2.2.1, ?_⟩
  · intro y hy
    exact (h y ((hball y hy).trans (by exact_mod_cast Nat.le_succ r))).mp (hP.2.1 hy)
  · rw [← boundary_eq_of_agreeOnBall hball h]
    exact hP.2.2.2.2

theorem Candidate.edist_le {K : ℕ} {ε : ℝ} {R P : Finset V}
    (hP : Candidate tail head K ε R P) {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    (underlying tail head).edist x y ≤ K :=
  (hP.2.2.1.edist_lt_card hx hy).le.trans (by exact_mod_cast hP.2.2.2.1)

omit [DecidableEq V] in
private theorem nameList_congr {key key' : V ↪ ℕ} {P : Finset V}
    (h : ∀ y ∈ P, key y = key' y) : nameList key P = nameList key' P := by
  have he : P.map key = P.map key' := by
    ext n
    simp only [Finset.mem_map]
    exact ⟨fun ⟨v, hv, hn⟩ => ⟨v, hv, (h v hv).symm.trans hn⟩,
      fun ⟨v, hv, hn⟩ => ⟨v, hv, (h v hv).trans hn⟩⟩
  simp only [nameList, he]

theorem roundSelected_congr_of_local_data {key key' : V ↪ ℕ} {K : ℕ} {ε : ℝ}
    {x : V} {P R S : Finset V} (hx : x ∈ P)
    (hnames : ∀ y, (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) → key y = key' y)
    (h : AgreeOnBall (underlying tail head) x (2*K+1) R S) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key' (candidatesOn tail head K ε) S := by
  have transfer {a b : V ↪ ℕ} {A B : Finset V}
      (hab : ∀ y, (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) → a y = b y)
      (hAB : AgreeOnBall (underlying tail head) x (2*K+1) A B)
      (hP : P ∈ roundSelected a (candidatesOn tail head K ε) A) :
      P ∈ roundSelected b (candidatesOn tail head K ε) B := by
    have hPC := mem_candidatesOn.mp ((mem_selected a).mp hP).1
    have hballP (y) (hy : y ∈ P) : (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) :=
      (hPC.edist_le hx hy).trans (by exact_mod_cast (by omega : K ≤ 2*K))
    apply (mem_selected b).mpr
    refine ⟨mem_candidatesOn.mpr (hPC.of_agreeOnBall hballP hAB), ?_⟩
    intro Q hQ hmeet
    have hQC := mem_candidatesOn.mp hQ
    obtain ⟨y, hyP, hyQ⟩ := Finset.not_disjoint_iff.mp hmeet
    have hballQ (z) (hz : z ∈ Q) : (underlying tail head).edist x z ≤ (↑(2*K) : ℕ∞) := by
      rw [two_mul]
      exact edist_le_add (hPC.edist_le hx hyP) (hQC.edist_le hyQ hz)
    rw [← nameList_congr (fun z hz => hab z (hballP z hz)),
      ← nameList_congr (fun z hz => hab z (hballQ z hz))]
    exact ((mem_selected a).mp hP).2 Q (mem_candidatesOn.mpr (hQC.of_agreeOnBall hballQ hAB.symm)) hmeet
  exact ⟨transfer hnames h, transfer (fun y hy => (hnames y hy).symm) h.symm⟩

theorem roundSelected_congr_of_agreeOnBall (key : V ↪ ℕ) {K : ℕ} {ε : ℝ}
    {x : V} {P R S : Finset V} (hx : x ∈ P)
    (h : AgreeOnBall (underlying tail head) x (2*K+1) R S) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key (candidatesOn tail head K ε) S :=
  roundSelected_congr_of_local_data hx (fun _ _ => rfl) h

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

universe u v

theorem uniform_spherical_candidates (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) (E : Type v) [DecidableEq V] [DecidableEq E] [Fintype E]
      (G : PortGraph V E) (ρ : G.Rotation), (underlying G.tail G.head).Connected →
      ρ.picture.GenusZero → (∀ v, Fintype.card (G.Port v) ≤ 4) →
      ∀ R : Finset V, R.Nonempty → ∃ P, Candidate G.tail G.head K ε R P := by
  have hδ : 0 < ε / (4 + ε) := by positivity
  obtain ⟨K, split⟩ := exists_smallPieces_of_balancedSeparators.{u} 11 _ (by norm_num) hδ
  refine ⟨K, ?_⟩
  intro V E _ _ _ G ρ hc hg hdeg R hR
  obtain ⟨D, hDR, blocks, hb, hsize, hcost⟩ := split V _ R (ρ.balancedSeparators hc hg R)
  have hcover : blocks.biUnion id = R \ D := by
    ext x
    exact Finset.mem_biUnion.trans ⟨fun ⟨P, hP, hx⟩ => hb.subset P hP hx, hb.cover x⟩
  obtain ⟨hsurv, hbudget⟩ := budget_of_deletion_fraction hR hDR hε.le hcost
  obtain ⟨P, _, hP⟩ := exists_candidate_of_deletions G.tail G.head R D blocks K ε hsurv
    hcover hb.disjoint (fun P hP => edgeClosed_of_adj _ _ _ _ (hb.closed P hP))
    (fun P hP => ⟨Finset.nonempty_coe_sort.mp (hb.connected P hP).nonempty, hb.connected P hP, hsize P hP⟩)
    (fun v _ => (card_incidentEdges_le_ports G v).trans (hdeg v)) hbudget
  exact ⟨P, hP⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : PortGraph V E) {r : V} {parent : V → V} {depth total : V → ℕ}

variable [LinearOrder (E × Bool)]

theorem observedFaces_eq_faceCount (hc : (underlying G.tail G.head).Connected)
    {record : E × Bool → (E × Bool) × ℕ} (ht : SubtreeTotals r parent (faceWeight G record) total) :
    observedFaces G r (total r) = PlanarFace.faceCount record := by
  cases isEmpty_or_nonempty E with
  | inl hempty =>
    simp [observedFaces, PlanarFace.faceCount_dartless]
  | inr hne =>
    have := PortGraph.Rotation.nonempty_ports_of_connected hc r
    simp [observedFaces, PlanarFace.faceCount, rawFaceTotal_root_eq G record ht]

theorem rootEuler_iff_genusZero [DecidableEq E] (ρ : G.Rotation)
    (hc : (underlying G.tail G.head).Connected) {record : E × Bool → (E × Bool) × ℕ}
    (hrec : PlanarFace.Valid ρ.picture.face record) {size edges faces : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size)
    (he : SubtreeTotals r parent (edgeWeight G) edges)
    (hf : SubtreeTotals r parent (faceWeight G record) faces) :
    (size r : ℤ) - edges r + observedFaces G r (faces r) = 2 ↔ ρ.picture.GenusZero := by
  rw [root_subtreeSize_eq_card hs, edgeTotal_root_eq G he, observedFaces_eq_faceCount G hc hf]
  exact ρ.certifiedEuler_iff_genusZero hc hrec

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize
universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E)

variable [DecidableEq E]

theorem CertificateChecks.member {N K : ℕ} {ε : ℝ} {c : Certificate V E}
    (h : M.CertificateChecks N K ε c) : Fintype.card V ≤ N ∧ M.Spherical := by
  let := M.graph.namedPortOrder ⟨c.name, h.tree.name_injective⟩ M.slots
  exact ⟨h.tree.size_root ▸ h.cap,
    (rootEuler_iff_genusZero M.graph M.num.rotation
      (underlying_connected_of_connectedFrom _ _ M.connected) h.face h.tree.sizes h.edges h.faces).mp h.euler⟩

omit [DecidableEq E] in
theorem CertificateChecks.unique {N K : ℕ} {ε : ℝ} (hcand : M.HasCandidates K ε)
    {c c' : Certificate V E} (h : M.CertificateChecks N K ε c) (h' : M.CertificateChecks N K ε c') :
    c = c' := by
  rcases c with ⟨a, f, e, b, p⟩
  rcases c' with ⟨a', f', e', b', p'⟩
  obtain rfl : a' = a := (existsUnique_treeNameRecord _ _ _ _ M.connected).unique h'.tree h.tree
  let := M.graph.namedPortOrder ⟨a'.name, h.tree.name_injective⟩ M.slots
  obtain rfl : f' = f := funext fun d => (h'.face.eq_canonical d).trans (h.face.eq_canonical d).symm
  have depth := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  obtain rfl : e' = e := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.edges h.edges
  obtain rfl : b' = b := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.faces h.faces
  obtain rfl : p' = p := funext fun x => recordsValid_unique _ _
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    h'.patches h.patches x (Finset.mem_univ x)
  rfl

theorem existsUnique_certificate {N K : ℕ} {ε : ℝ} (hN : Fintype.card V ≤ N)
    (hs : M.Spherical) (hcand : M.HasCandidates K ε) :
    ∃! c, M.CertificateChecks N K ε c := by
  obtain ⟨a, ht, -⟩ := existsUnique_treeNameRecord M.graph M.root M.slotNat M.slotNat_injective M.connected
  let key : V ↪ ℕ := ⟨a.name, ht.name_injective⟩
  let := M.graph.namedPortOrder key M.slots
  let φ := M.num.rotation.picture.face
  let f := fun d => (PlanarFace.leastPort φ d, PlanarFace.forwardDistance φ d)
  have hf : PlanarFace.Valid φ f := PlanarFace.canonical_valid φ
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective ht.distances
  obtain ⟨e, he, -⟩ := existsUnique_subtreeTotals M.root _ _ (edgeWeight M.graph) hd
  obtain ⟨b, hb, -⟩ := existsUnique_subtreeTotals M.root _ _ (faceWeight M.graph f) hd
  obtain ⟨p, hp⟩ := exists_recordsValid key (candidatesOn M.graph.tail M.graph.head K ε)
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    (show (Finset.univ : Finset V).card ≤ N by simpa using hN)
  let c : Certificate V E := ⟨a, f, e, b, p⟩
  have hc : M.CertificateChecks N K ε c :=
    ⟨ht, ht.size_root.trans_le hN, hf, he, hb,
      (rootEuler_iff_genusZero M.graph M.num.rotation
        (underlying_connected_of_connectedFrom _ _ M.connected) hf ht.sizes he hb).mpr hs, hp⟩
  exact ⟨c, hc, fun _ h => h.unique M hcand hc⟩

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch
open Finset

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)

theorem mem_canonicalBlocks {R P : Finset V} {N : ℕ} :
    P ∈ canonicalBlocks key tail head K ε R N ↔ ∃ t < N,
      P ∈ roundSelected key (candidatesOn tail head K ε)
        (residual key (candidatesOn tail head K ε) R t) := by
  let C := candidatesOn tail head K ε
  have mem_union (L : List (Finset (Finset V))) :
      P ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, P ∈ B := by
    induction L with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [canonicalBlocks, mem_union]
  constructor
  · rintro ⟨B,hB,hP⟩
    obtain ⟨t,ht,rfl⟩ := (mem_patchRounds key C).mp hB
    exact ⟨t,ht,hP⟩
  · rintro ⟨t,ht,hP⟩
    exact ⟨_,(mem_patchRounds key C).mpr ⟨t,ht,rfl⟩,hP⟩

theorem patchName_eq_of_mem {R P : Finset V} {N : ℕ} {record : V → ℕ × ℕ}
    (h : RecordsValid key (candidatesOn tail head K ε) R N record)
    (hP : P ∈ canonicalBlocks key tail head K ε R N) {x : V} (hx : x ∈ P) :
    (record x).2 = leastName key P := by
  obtain ⟨t,_,ht⟩ := (mem_canonicalBlocks ..).mp hP
  exact congrArg Prod.snd (record_eq_of_valid key _ (fun _ _ h => ⟨(mem_candidatesOn.mp h).1,
    (mem_candidatesOn.mp h).2.1⟩) h ht hx)

omit [DecidableEq V] [Fintype E] in
private theorem exists_name_eq_leastName {P : Finset V} (hp : P.Nonempty) :
    ∃ v ∈ P, key v = leastName key P := by
  simpa [leastName, hp] using (Finset.mem_map.mp (Finset.min'_mem (P.map key) (hp.map)))

theorem eq_of_eq_leastName {blocks : Finset (Finset V)} (hd : (↑blocks : Set (Finset V)).PairwiseDisjoint id)
    {P Q : Finset V} (hP : P ∈ blocks) (hQ : Q ∈ blocks) (hp : P.Nonempty) (hq : Q.Nonempty)
    (he : leastName key P = leastName key Q) : P = Q := by
  obtain ⟨x,hx,hxn⟩ := exists_name_eq_leastName key hp
  obtain ⟨y,hy,hyn⟩ := exists_name_eq_leastName key hq
  obtain rfl : x = y := key.injective ((hxn.trans he).trans hyn.symm)
  by_contra hn
  exact Finset.disjoint_left.mp (hd hP hQ hn) hx hy

end PlanarPatch

namespace PortGraph.RootedMap

open PlanarPatch Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

theorem CertificateChecks.patchFiber_mem (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) (v : V) :
    patchFiber (fun x => (c.patch x).2) v ∈ canonicalBlocks ⟨c.name,h.tree.name_injective⟩
      M.graph.tail M.graph.head K ε univ N := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨hcov,hd,hb,-⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have cover (v : V) : ∃ P ∈ B, v ∈ P :=
    Finset.mem_biUnion.mp (hcov ▸ mem_univ v : v ∈ B.biUnion id)
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have fiber {v : V} {P : Finset V} (hP : P ∈ B) (hv : v ∈ P) :
      patchFiber (fun x => (c.patch x).2) v = P := by
    ext x
    simp only [patchFiber, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨Q,hQ,hxQ⟩ := cover x
      have he := (name hQ hxQ).symm.trans (hx.trans (name hP hv))
      exact eq_of_eq_leastName key hd hQ hP (hb Q hQ).1 (hb P hP).1 he ▸ hxQ
    · intro hx
      exact (name hP hx).trans (name hP hv).symm
  obtain ⟨P,hP,hv⟩ := cover v
  rwa [fiber hP hv]

theorem CertificateChecks.partition (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) :
    (∀ v, Connected M.graph.tail M.graph.head (patchFiber (fun x => (c.patch x).2) v) ∧
      (patchFiber (fun x => (c.patch x).2) v).card ≤ K) ∧
      ((univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2)).card : ℝ) ≤
        ε * Fintype.card V := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨_,_,hb,hcut⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have hfib := h.patchFiber_mem M hc
  refine ⟨fun v => (hb _ (hfib v)).2, ?_⟩
  have he : univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2) =
        crossing M.graph.tail M.graph.head univ B := by
      ext e
      simp only [crossing, mem_filter, mem_univ, true_and]
      constructor
      · rintro hn ⟨P,hP,ht,hh⟩
        exact hn ((name hP ht).trans (name hP hh).symm)
      · intro hsep hsame
        exact hsep ⟨_,hfib (M.graph.tail e),mem_filter.mpr ⟨mem_univ _,rfl⟩,
          mem_filter.mpr ⟨mem_univ _,hsame.symm⟩⟩
  rw [he]
  simpa using hcut

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [DecidableEq V] (key : V ↪ ℕ)

omit [DecidableEq V] in
theorem nameList_map (P : Finset V) :
    nameList (Function.Embedding.refl ℕ) (P.map key) = nameList key P := by
  simp [nameList]

omit [DecidableEq V] in
theorem leastName_map (P : Finset V) :
    leastName (Function.Embedding.refl ℕ) (P.map key) = leastName key P := by
  classical
  by_cases h : P.Nonempty
  · simp [leastName,h,h.map]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, leastName]

theorem mem_selected_map_iff {C : Finset (Finset V)} {P : Finset V} :
    P.map key ∈ selected (Function.Embedding.refl ℕ) (C.image (Finset.map key)) ↔
      P ∈ selected key C := by
  have hmem {Q : Finset V} : Q.map key ∈ C.image (Finset.map key) ↔ Q ∈ C := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨w,hw,h⟩ => Finset.map_injective key h ▸ hw, fun h => ⟨_,h,rfl⟩⟩
  rw [mem_selected,mem_selected,hmem]
  apply and_congr_right
  intro _
  constructor
  · intro h Q hQ hd
    simpa only [nameList_map] using h (Q.map key) (hmem.mpr hQ)
      (fun hd' => hd ((Finset.disjoint_map key).mp hd'))
  · intro h Q hQ hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hQ
    simpa only [nameList_map] using h q hq (fun hd' => hd ((Finset.disjoint_map key).mpr hd'))

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph
open PlanarCertSize
open RootedMap (paddedDirection)

namespace PortView

variable {A : Type*}
variable {V E : Type*} {G : PortGraph V E} (num : G.FourPortNumbering) (b : V → A)

theorem shorten_actual {r s : ℕ} (h : s ≤ r) (v : V) :
    shorten h (actual num b r v) = actual num b s v := by
  induction r generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ r ih =>
    unfold shorten
    split
    · rename_i hs
      have trunc : ∀ (n : ℕ) (x : V), truncate n (actual num b (n+1) x) = actual num b n x := by
        intro n
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih' =>
          intro x
          apply Prod.ext
          · rfl
          funext i
          simp only [actual, truncate, Option.map_map]
          cases G.portStep num x i with
          | none => rfl
          | some w => exact congrArg (fun t => some (w.2,t)) (ih' w.1)
      rw [trunc, ih hs]
    · obtain rfl : s = r + 1 := by omega
      rfl

end PortView

namespace MapLabelTests

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (T : MapLabelTests A) (M : RootedMap V E)

private theorem slot_exists (v : V) (i : Fin 4) :
    (∃ p, M.slots v p = i) ↔ i.val < (M.typeAt v).degree.val := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (M.num v p).isLt
  · intro h
    refine ⟨(M.num v).symm ⟨i.val,h⟩, Fin.ext ?_⟩
    change ((M.num v) ((M.num v).symm _) : ℕ) = _
    simp

theorem pass_views_iff {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop)
    (z : V → PortView (BaseAlphabet N) (r+1)) :
    (views r valid).Pass M z ↔
      z = PortView.actual M.slots (fun v => (z v).1) (r+1) ∧
      ∀ v, valid (z v) ∧ (z v).1.1 = (M.typeAt v).root ∧
        (z v).1.2.1 = paddedDirection (M.typeAt v) := by
  let b := fun v => (z v).1
  have loc := PortView.localTests_iff_vertex_edge M.slots b (r+1) z
  rw [← PortView.localTests_iff, loc]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨⟨fun v => ⟨rfl,fun i hi => (hv v).2.2.2 i
      (Nat.le_of_not_gt (fun h => hi ((slot_exists M v i).mpr h)))⟩, he⟩,
      fun v => ⟨(hv v).1,(hv v).2.1,(hv v).2.2.1⟩⟩
  · rintro ⟨⟨hv,he⟩,ht⟩
    refine ⟨fun v => ⟨(ht v).1,(ht v).2.1,(ht v).2.2,fun i hi => ?_⟩,he⟩
    exact (hv v).2 i (fun h => (Nat.not_lt_of_ge hi) ((slot_exists M v i).mp h))

end MapLabelTests
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

private theorem local_card (R P : Finset V) (v : V) :
    (univ.filter (fun p : M.graph.Port v => otherEnd M.graph p ∈ R \ P)).card =
    (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
      w ∈ R ∧ w ∉ P)).card := by
  apply card_nbij (M.slots v)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, _, _, M.graph.portStep_port M.slots p,
      mem_sdiff.mp (mem_filter.mp hp).2⟩
  · exact (M.slots v).injective.injOn
  · intro i hi
    obtain ⟨w,j,hs,hw⟩ := (mem_filter.mp hi).2
    by_cases h : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := h
      rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1] at hw
      exact ⟨p, mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr hw⟩, rfl⟩
    · rw [portStep_missing _ _ _ _ h] at hs
      contradiction

theorem boundary_card_eq_slots (R P : Finset V) :
    (boundary M.graph.tail M.graph.head R P).card = ∑ v ∈ P,
      (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
        w ∈ R ∧ w ∉ P)).card := by
  classical
  let f (d : E × Bool) : ℕ := if M.graph.vertex d.1 d.2 ∈ P ∧
    M.graph.vertex d.1 (!d.2) ∈ R \ P then 1 else 0
  let e := Equiv.sigmaFiberEquiv (fun d : E × Bool => M.graph.vertex d.1 d.2)
  calc
    _ = ∑ d : E × Bool, f d := by
      rw [boundary, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro d _
      rw [Fintype.sum_bool]
      by_cases ht : M.graph.tail d ∈ P <;> by_cases hh : M.graph.head d ∈ P <;>
        simp [f, vertex, ht, hh]
    _ = ∑ v, ∑ p : M.graph.Port v, f p.val := by
      rw [← e.sum_comp f]
      exact Fintype.sum_sigma _
    _ = ∑ v, if v ∈ P then (univ.filter (fun p : M.graph.Port v =>
        otherEnd M.graph p ∈ R \ P)).card else 0 := by
      apply sum_congr rfl
      intro v _
      have src (p : M.graph.Port v) : M.graph.vertex p.val.1 p.val.2 = v := p.property
      simp only [f, src, otherEnd]
      by_cases hv : v ∈ P <;> simp [hv]
    _ = _ := by
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl (fun v _ => local_card M R P v)

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

theorem adj_iff_step {v w : V} :
    (underlying M.graph.tail M.graph.head).Adj v w ↔
      v ≠ w ∧ ∃ i j, M.graph.portStep M.slots v i = some (w,j) := by
  constructor
  · rintro ⟨hne,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.tail e) ⟨(e,false),rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.head e) ⟨(e,true),rfl⟩⟩
  · rintro ⟨hne,i,j,h⟩
    by_cases hp : ∃ p, M.slots v p = i
    · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hp
      rw [portStep_port] at h
      have hh := congrArg Prod.fst (Option.some.inj h)
      cases s
      · exact ⟨hne, e, Or.inl ⟨rfl,hh⟩⟩
      · exact ⟨hne, e, Or.inr ⟨hh,rfl⟩⟩
    · rw [portStep_missing _ _ _ _ hp] at h
      contradiction

variable {A : Type*}

theorem patchRows_actual (b : V → A) (r : ℕ) (v : V) (s : PortView A 1) :
    s ∈ patchRows r (PortView.actual M.slots b (r+1) v) ↔
      ∃ w, (underlying M.graph.tail M.graph.head).edist v w ≤ r ∧
        PortView.actual M.slots b 1 w = s := by
  classical
  let G := underlying M.graph.tail M.graph.head
  induction r generalizing v with
  | zero =>
    simp [patchRows, eq_comm (a := s)]
  | succ r ih =>
    have mem : s ∈ patchRows (r+1) (PortView.actual M.slots b (r+1+1) v) ↔
        PortView.actual M.slots b 1 v = s ∨
          ∃ w i j, M.graph.portStep M.slots v i = some (w,j) ∧
            s ∈ patchRows r (PortView.actual M.slots b (r+1) w) := by
      rw [patchRows, Finset.mem_insert, PortView.shorten_actual]
      apply or_congr eq_comm
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        change s ∈ (match (M.graph.portStep M.slots v i).map (fun a => (a.2, PortView.actual M.slots b (r+1) a.1)) with
          | none => ∅ | some (_,z) => patchRows r z) at hi
        cases h : M.graph.portStep M.slots v i with
        | none => simp [h] at hi
        | some p => exact ⟨p.1, i, p.2, h, by simpa [h] using hi⟩
      · rintro ⟨w,i,j,h,hs⟩
        exact ⟨i, by simpa [PortView.actual,h] using hs⟩
    rw [mem]
    constructor
    · rintro (hc | ⟨w,i,j,h,hw⟩)
      · exact ⟨v, by simp, hc⟩
      · obtain ⟨y,hy,hys⟩ := (ih w).mp hw
        have hd : G.edist v w ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| by
          by_cases hv : v = w
          · exact Or.inr hv
          · exact Or.inl ((adj_iff_step M).mpr ⟨hv,i,j,h⟩)
        exact ⟨y, SimpleGraph.edist_triangle.trans
          (by simpa [add_comm] using add_le_add hd hy), hys⟩
    · rintro ⟨y,hy,hys⟩
      have hc : G.Connected := underlying_connected_of_connectedFrom _ _ M.connected
      obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_edist v y
      have hp' : p.length ≤ r+1 := by exact_mod_cast hp.trans_le hy
      cases p with
      | nil => exact Or.inl hys
      | @cons _ w _ a p =>
        obtain ⟨_, i,j,hs⟩ := (adj_iff_step M).mp a
        refine Or.inr ⟨w,i,j,hs,(ih w).mpr ⟨y,p.edist_le.trans ?_,hys⟩⟩
        exact_mod_cast Nat.le_of_succ_le_succ hp'

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)
variable (r : ℕ) (v : V)

include hk in
theorem namedRemaining_actual (t : ℕ) :
    namedRemaining (observedRows M b r v) t = (reportedBall M b r v t).map key := by
  classical
  ext x
  simp only [namedRemaining, Finset.mem_image, Finset.mem_filter, observedRows, patchRows_actual,
    Finset.mem_map, reportedBall, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s,⟨⟨w,hw,rfl⟩,ht⟩,rfl⟩
    exact ⟨w,⟨ht,hw⟩,(hk w).symm⟩
  · rintro ⟨w,⟨ht,hw⟩,rfl⟩
    exact ⟨_,⟨⟨w,hw,rfl⟩,ht⟩,hk w⟩

include hk in
theorem namedStep_actual {x y : V} (i : Fin 4)
    (hx : (underlying M.graph.tail M.graph.head).edist v x ≤ r) :
    namedStep (observedRows M b r v) (key x) i (key y) ↔
      ∃ j, M.graph.portStep M.slots x i = some (y,j) := by
  classical
  have target (a : V) : rowTarget (PortView.actual M.slots b 1 a) i =
      (M.graph.portStep M.slots a i).map (fun p => key p.1) := by
    cases h : M.graph.portStep M.slots a i <;> simp [rowTarget,PortView.actual,h,hk]
  constructor
  · rintro ⟨s,hs,hn,ht⟩
    obtain ⟨a,_,rfl⟩ := (patchRows_actual M b r v s).mp hs
    obtain rfl : a = x := key.injective ((hk a).symm.trans hn)
    rw [target] at ht
    cases h : M.graph.portStep M.slots a i with
    | none => simp [h] at ht
    | some p =>
      have he : p.1 = y := key.injective (by simpa [h] using ht)
      exact ⟨p.2, by simp [← he]⟩
  · rintro ⟨j,h⟩
    refine ⟨_, (patchRows_actual M b r v _).mpr ⟨x,hx,rfl⟩,hk x,?_⟩
    rw [target,h]
    rfl

include hk in
theorem namedConnected_actual {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    ((namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ)).Connected ↔
      Connected M.graph.tail M.graph.head P := by
  classical
  have hball {x : V} (hx : x ∈ P) :=
    (Finset.mem_filter.mp (hP hx)).2.2
  let iso : (underlying M.graph.tail M.graph.head).induce (P : Set V) ≃g
      (namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ) :=
    { toEquiv := Finset.equivMap key P
      map_rel_iff' := by
        intro x y
        change (key x.val ≠ key y.val ∧ _) ↔ (underlying M.graph.tail M.graph.head).Adj x y
        simp only [ne_eq, key.injective.eq_iff]
        constructor
        · rintro ⟨hne,⟨i,hs⟩ | ⟨i,hs⟩⟩
          · exact (adj_iff_step M).mpr ⟨hne,i,(namedStep_actual M b key hk r v i (hball x.property)).mp hs⟩
          · exact ((adj_iff_step M).mpr ⟨Ne.symm hne,i,(namedStep_actual M b key hk r v i (hball y.property)).mp hs⟩).symm
        · intro h
          obtain ⟨hne,i,hs⟩ := (adj_iff_step M).mp h
          exact ⟨hne, Or.inl ⟨i, (namedStep_actual M b key hk r v i (hball x.property)).mpr hs⟩⟩ }
  exact iso.connected_iff.symm

include hk in
theorem namedBoundary_actual_slots {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    namedBoundary (observedRows M b r v) ((reportedBall M b r v t).map key) (P.map key) =
      ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 =>
        ∃ y j, M.graph.portStep M.slots x i = some (y,j) ∧ y ∈ reportedBall M b r v t ∧ y ∉ P)).card := by
  classical
  rw [namedBoundary, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hball := (Finset.mem_filter.mp (hP hx)).2.2
  constructor
  · rintro ⟨a,⟨ha,hp⟩,hs⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj⟩ := (namedStep_actual M b key hk r v i hball).mp hs
    exact ⟨y,j,hj,hy,fun h => hp (Finset.mem_map_of_mem _ h)⟩
  · rintro ⟨y,j,hj,hy,hp⟩
    exact ⟨key y,⟨Finset.mem_map_of_mem _ hy, fun h => hp ((Finset.mem_map' _).mp h)⟩,
      (namedStep_actual M b key hk r v i hball).mpr ⟨j,hj⟩⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)

include hk in
private theorem namedCandidates_actual (K r t : ℕ) (ε : ℝ) (v : V) :
    namedCandidates (observedRows M b r v) K ε (namedRemaining (observedRows M b r v) t) =
      (candidatesOn M.graph.tail M.graph.head K ε (reportedBall M b r v t)).image (Finset.map key) := by
  classical
  let R := reportedBall M b r v t
  let rows := observedRows M b r v
  have hc (P : Finset V) (hP : P ⊆ R) :
      P.map key ∈ namedCandidates rows K ε (R.map key) ↔ Candidate M.graph.tail M.graph.head K ε R P := by
    have hb : namedBoundary rows (R.map key) (P.map key) = (boundary M.graph.tail M.graph.head R P).card := by
      refine (namedBoundary_actual_slots M b key hk r v hP).trans ?_
      convert! (boundary_card_eq_slots M R P).symm using 3
      all_goals try with_reducible_and_instances rfl
    have hconn : ((namedGraph rows).induce (P.map key : Set ℕ)).Connected ↔
        Connected M.graph.tail M.graph.head P := namedConnected_actual M b key hk r v hP
    simp only [namedCandidates, Finset.mem_filter, Finset.mem_powerset, Finset.map_subset_map,
      Finset.map_nonempty, Finset.card_map, hconn, hb, Candidate]
    tauto
  rw [namedRemaining_actual M b key hk r v]
  ext Q
  constructor
  · intro h
    have hQ := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
    obtain ⟨P,hP,rfl⟩ := Finset.subset_map_iff.mp hQ
    exact Finset.mem_image.mpr ⟨P,mem_candidatesOn.mpr ((hc P hP).mp h),rfl⟩
  · intro h
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp h
    have hm := mem_candidatesOn.mp hP
    exact (hc P hm.2.1).mpr hm

include hk in
private theorem centeredSelected_actual (K t : ℕ) (ε : ℝ) (v : V) (Q : Finset ℕ) :
    let rows := observedRows M b (2*K+1) v
    let C := candidatesOn M.graph.tail M.graph.head K ε
    let R := reportedRemaining Finset.univ (patchRecord b) t
    (Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t)) ∧ key v ∈ Q) ↔
      ∃ P ∈ roundSelected key C R, v ∈ P ∧ P.map key = Q := by
  classical
  dsimp only
  rw [namedCandidates_actual M b key hk]
  have restrict (P : Finset V) (hv : v ∈ P) :
      P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedBall M b (2*K+1) v t) ↔
        P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedRemaining Finset.univ (patchRecord b) t) := by
    apply roundSelected_congr_of_agreeOnBall key hv
    intro u hu
    change (u ∈ Finset.univ.filter fun w => _ ∧ _) ↔ u ∈ Finset.univ.filter _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_left hu
  constructor
  · rintro ⟨hs,hv⟩
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ((mem_selected _).mp hs).1
    have hv' := (Finset.mem_map' key).mp hv
    exact ⟨P,(restrict P hv').mp ((mem_selected_map_iff key).mp hs),hv',rfl⟩
  · rintro ⟨P,hP,hv,rfl⟩
    exact ⟨(mem_selected_map_iff key).mpr ((restrict P hv).mpr hP), Finset.mem_map_of_mem _ hv⟩

theorem patchValid_actual_iff (hk' : Function.Injective (fun v => vertexVal (b v) .preorderName))
    (K : ℕ) (ε : ℝ) :
    (∀ v, patchValid K ε (PortView.actual M.slots b (2*K+2) v)) ↔
      RecordsValid ⟨_,hk'⟩ (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N (patchRecord b) := by
  classical
  let key : V ↪ ℕ := ⟨_,hk'⟩
  let C := candidatesOn M.graph.tail M.graph.head K ε
  let R := fun t => reportedRemaining Finset.univ (patchRecord b) t
  have checks (v : V) (t : ℕ) :
      let rows := observedRows M b (2*K+1) v
      let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
      (((patchRecord b v).1 = t+1 ↔ ∃ Q ∈ B, key v ∈ Q) ∧
        ∀ Q ∈ B, key v ∈ Q → (patchRecord b v).2 = leastName (Function.Embedding.refl ℕ) Q) ↔
      (((patchRecord b v).1 = t+1 ↔ ∃ P ∈ roundSelected key C (R t), v ∈ P) ∧
        ∀ P ∈ roundSelected key C (R t), v ∈ P → (patchRecord b v).2 = leastName key P) := by
    dsimp only
    have equiv := centeredSelected_actual M b key (fun _ => rfl) K t ε v
    have hex :
        (∃ Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates (observedRows M b (2*K+1) v) K ε (namedRemaining (observedRows M b (2*K+1) v) t)), key v ∈ Q) ↔
        ∃ P ∈ roundSelected key C (R t), v ∈ P := by
      constructor
      · rintro ⟨Q,hQ,hv⟩
        obtain ⟨P,hP,hv',_⟩ := (equiv Q).mp ⟨hQ,hv⟩
        exact ⟨P,hP,hv'⟩
      · rintro ⟨P,hP,hv⟩
        have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
        exact ⟨_,hh.1,hh.2⟩
    rw [hex]
    apply and_congr_right
    intro _
    constructor
    · intro h P hP hv
      have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
      simpa only [leastName_map] using h _ hh.1 hh.2
    · intro h Q hQ hv
      obtain ⟨P,hP,hv',rfl⟩ := (equiv Q).mp ⟨hQ,hv⟩
      simpa only [leastName_map] using h _ hP hv'
  constructor
  · intro h
    exact ⟨fun v _ => ⟨(h v).1,(h v).2.1⟩, fun v _ t ht => (checks v t).mp ((h v).2.2 t ht)⟩
  · intro h v
    have hv := h.1 v (Finset.mem_univ _)
    exact ⟨hv.1,hv.2,fun t ht => (checks v t).mpr (h.2 v (Finset.mem_univ _) t ht)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize

variable {N : ℕ} {A D : Type*}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

theorem baseDegree_eq (x : BaseAlphabet N) (θ : MapType)
    (hx : x.2.1 = RootedMap.paddedDirection θ) : baseDegree x = θ.degree.val := by
  unfold baseDegree
  rw [hx]
  let u : Fin θ.degree.val ↪ Fin 4 := Fin.castLEEmb (Nat.le_of_lt_succ θ.degree.isLt)
  have he : Finset.univ.filter (fun i => (RootedMap.paddedDirection θ i).isSome) =
      Finset.univ.map u := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    by_cases hi : i.val < θ.degree.val
    · exact ⟨fun _ => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,
        fun _ => by simp [RootedMap.paddedDirection, hi]⟩
    · simp only [RootedMap.paddedDirection, hi, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists]
      intro j hj
      exact hi (hj ▸ j.isLt)
  rw [he]
  simp

theorem nextSlot_port {v : V} (p : M.graph.Port v) :
    nextSlot (M.typeAt v).degree.val (M.slots v p) = M.slots v (M.num.successor v p) := by
  have h : (M.slots v p).val < (M.typeAt v).degree.val ∧ (M.typeAt v).degree.val ≤ 4 :=
    ⟨(M.num v p).isLt, M.degree v⟩
  apply Fin.ext
  simp only [nextSlot, dite_eq_left h, Fin.val_castLE]
  change _ = ((M.num v) ((M.num v).symm (finRotate _ ((M.num v) p)))).val
  simp
  rfl

theorem atDart_val {v : V} (p : M.graph.Port v) (g : BaseAlphabet N → Fin 4 → A) :
    atDart M b g p.val = g (b v) (M.slots v p) := by
  rcases p with ⟨p,rfl⟩
  rfl

theorem faceTest_iff (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)) :
    (∀ v, faceTest (PortView.actual M.slots b 1 v)) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) ∧
      ∀ v i, (¬∃ p, M.slots v p = i) → ∀ f, portVal (b v) i f = 0 := by
  let check (v : V) (p : M.graph.Port v) :=
    faceStep (b v) (M.slots v p) (b (M.graph.vertex p.val.1 (!p.val.2))) (M.slots _ (M.num.successor _ (M.graph.pairedPort p)))
  have hact (v : V) (p : M.graph.Port v) :
      (PortView.actual M.slots b 1 v).2 (M.slots v p) =
        some (M.slots _ (M.graph.pairedPort p), b (M.graph.vertex p.val.1 (!p.val.2))) := by
    simp [PortView.actual]
    rfl
  have hn (v : V) (i : Fin 4) (hi : ¬∃ p, M.slots v p = i) :
      (PortView.actual M.slots b 1 v).2 i = none := by simp [PortView.actual, hi]
  have hc : (∀ v (p : M.graph.Port v), check v p) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) := by
    have hφ {v : V} (p : M.graph.Port v) :
        M.num.rotation.picture.face p.val = (M.num.successor _ (M.graph.pairedPort p)).val :=
      M.num.turn_port (M.graph.pairedPort p)
    let eqn := fun d => atDart M b faceKey (M.num.rotation.picture.face d) = atDart M b faceKey d ∧
      atDart M b faceKey d ≤ atDart M b selfKey d ∧
      (atDart M b faceKey d = atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d = 0) ∧
      (atDart M b faceKey d ≠ atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d =
        atDart M b (fun x i => portVal x i .forwardDistance) (M.num.rotation.picture.face d) + 1)
    have iff_at {v : V} (p : M.graph.Port v) : eqn p.val ↔ check v p := by
      simp only [eqn, hφ, atDart_val, check, faceStep]
    exact ⟨fun hh d => (iff_at (⟨d,rfl⟩ : M.graph.Port _)).mpr (hh _ _),
      fun hh v p => (iff_at p).mp (hh p.val)⟩
  rw [← hc]
  constructor
  · intro h
    refine ⟨fun v p => ?_, fun v i hi => ?_⟩
    · have hp := h v (M.slots v p)
      rw [hact] at hp
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using hp
    · have hp := h v i
      rwa [hn _ _ hi] at hp
  · rintro ⟨h,hnone⟩ v i
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rw [hact]
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using h v p
    · rw [hn _ _ hi]
      exact hnone v i hi

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize Equiv.Perm

variable {N : ℕ}

variable {D : Type*} (φ : Equiv.Perm D) (own claim : D → FaceKey) (dist : D → ℕ)

theorem CodedFaceEquations.hit (h : CodedFaceEquations φ own claim dist) (d : D) :
    own ((φ ^ dist d) d) = claim d := by
  induction d using (measure dist).wf.induction with
  | h d ih =>
    by_cases he : claim d = own d
    · rw [(h d).2.2.1 he, pow_zero, one_apply, he]
    · have hs := (h d).2.2.2 he
      have hh := ih (φ d) (by change dist (φ d) < dist d; omega)
      rw [hs, pow_succ, mul_apply, hh, (h d).1]

theorem decodeFace_valid [LinearOrder D] (ho : StrictMono own)
    (h : CodedFaceEquations φ own claim dist) : PlanarFace.Valid φ (decodeFace φ dist) where
  constant d := ho.injective (by
    change own ((φ ^ dist (φ d)) (φ d)) = own ((φ ^ dist d) d)
    rw [h.hit, h.hit, (h d).1])
  lower d := ho.le_iff_le.mp (by
    change own ((φ ^ dist d) d) ≤ own d
    rw [h.hit]
    exact (h d).2.1)
  zero d hd := (h d).2.2.1 ((h.hit φ own claim dist d).symm.trans (congrArg own hd))
  step d hd := (h d).2.2.2 (fun he => hd (ho.injective ((h.hit φ own claim dist d).trans he)))

theorem codedFaceEquations_of_valid [LinearOrder D] (ho : StrictMono own)
    {f : D → D × ℕ} (hf : PlanarFace.Valid φ f) :
    CodedFaceEquations φ own (fun d => own (f d).1) (fun d => (f d).2) :=
  fun d => ⟨congrArg own (hf.constant d), ho.monotone (hf.lower d),
    fun he => hf.zero d (ho.injective he), fun he => hf.step d (fun hh => he (congrArg own hh))⟩

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

theorem selfKey_strictMono (hinj : Function.Injective (fun v => vertexVal (b v) .preorderName)) :
    letI := M.graph.namedPortOrder ⟨_,hinj⟩ M.slots
    StrictMono (atDart M b selfKey) := by
  let key : V ↪ ℕ := ⟨_,hinj⟩
  let := M.graph.namedPortOrder key M.slots
  intro a d h
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (M.graph.namedPortOrder_lt key M.slots a d).mp h with hl | ⟨he,hl⟩
  · exact Or.inl hl
  · exact Or.inr ⟨he, Nat.succ_lt_succ hl⟩

theorem card_slots_filter (v : V) (P : Fin 4 → Prop) [DecidablePred P]
    (hP : ∀ i, P i → ∃ p, M.slots v p = i) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun p : M.graph.Port v => P (M.slots v p))).card := by
  symm
  apply Finset.card_bij (fun p _ => M.slots v p)
  · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  · exact fun _ _ _ _ he => (M.slots v).injective he
  · intro i hi
    obtain ⟨p,rfl⟩ := hP i (Finset.mem_filter.mp hi).2
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,rfl⟩

theorem padded_at_port {v : V} (p : M.graph.Port v) :
    RootedMap.paddedDirection (M.typeAt v) (M.slots v p) = some p.val.2 := by
  unfold RootedMap.paddedDirection
  have hi : (M.slots v p).val < (M.typeAt v).degree.val := (M.num v p).isLt
  rw [dite_eq_left hi]
  change some (((M.num v).symm (M.num v p)).val.2) = _
  simp

theorem exists_port_of_padded {v : V} (i : Fin 4)
    (hi : (RootedMap.paddedDirection (M.typeAt v) i).isSome) : ∃ p, M.slots v p = i := by
  unfold RootedMap.paddedDirection at hi
  split at hi
  · rename_i h
    exact ⟨(M.num v).symm ⟨i.val,h⟩, Fin.ext (by simp [RootedMap.slots])⟩
  · cases hi

theorem tailCount_eq (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)) (v : V) :
    tailCount (b v) = PlanarPatch.edgeWeight M.graph v := by
  classical
  unfold tailCount
  rw [card_slots_filter M v _ (fun i hi => exists_port_of_padded M i (by rw [← ht v, hi]; rfl))]
  simp [PlanarPatch.edgeWeight, ht, padded_at_port]

theorem markedCount_eq (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v))
    {f : E × Bool → (E × Bool) × ℕ} [LinearOrder (E × Bool)]
    (hinj : Function.Injective (atDart M b selfKey))
    (hf : ∀ p, atDart M b faceKey p = atDart M b selfKey (f p).1) (v : V) :
    markedCount (b v) = PlanarPatch.faceWeight M.graph f v := by
  classical
  unfold markedCount
  rw [card_slots_filter M v _ (fun i hi => exists_port_of_padded M i (by rw [← ht v]; exact hi.1))]
  unfold PlanarPatch.faceWeight
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, padded_at_port,
    Option.isSome_some, eq_self, true_and]
  rw [← atDart_val M b p faceKey, ← atDart_val M b p selfKey, hf, hinj.eq_iff]

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize PortView
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

theorem portStep_reverse {v w : V} {i j : Fin 4}
    (h : M.graph.portStep M.slots v i = some (w,j)) : M.graph.portStep M.slots w j = some (v,i) := by
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hi
    rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    cases s <;> exact M.graph.portStep_port M.slots _
  · rw [portStep_missing _ _ _ _ hi] at h
    contradiction

variable {N : ℕ} (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (fun v => vertexVal (b v) .distance))
  (hp : ∀ v, vertexVal (b v) .parentPort = if h : v=M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h)+1)

private theorem childAt_iff_step (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧ vertexVal (b w) .parentPort = j.val+1 ∧ b w=a := by
  cases he : M.graph.portStep M.slots v i with
  | none => simp [childAt, actual, he]
  | some p =>
    rcases p with ⟨w,j⟩
    by_cases eq : vertexVal (b w) .parentPort = j.val + 1 <;> simp [childAt, actual, he, eq]

include hp in

theorem childAt_actual_iff (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w ∈ treeChildren M.root (canonicalParent M.graph M.slotNat M.slotNat_injective hd) v,
        canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd w = i.val ∧ b w = a := by
  rw [childAt_iff_step]
  constructor
  · rintro ⟨w,j,he,hj,rfl⟩
    have hn : w ≠ M.root := by
      rintro rfl
      simp [hp] at hj
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hj' : M.slots w p = j := Fin.ext (by
      rw [hp, dite_eq_right hn] at hj
      exact Nat.add_right_cancel hj)
    have hrev := portStep_reverse M he
    rw [← hj', portStep_port, Option.some.injEq, Prod.mk.injEq] at hrev
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn,
      (canonicalParent_eq_otherEnd _ _ _ hd w hn).trans hrev.1⟩,
      (canonicalSiblingSlot_eq _ _ _ hd w hn).trans (congrArg Fin.val hrev.2), rfl⟩
  · rintro ⟨w,hw,hs,rfl⟩
    obtain ⟨hn, hv⟩ := (Finset.mem_filter.mp hw).2
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hdst : otherEnd M.graph p = v := (canonicalParent_eq_otherEnd _ _ _ hd w hn).symm.trans hv
    have hslot : M.slots _ (reversePort M.graph p) = i :=
      Fin.ext ((canonicalSiblingSlot_eq _ _ _ hd w hn).symm.trans hs)
    have he := M.graph.portStep_port M.slots p
    change M.graph.portStep M.slots w (M.slots w p) =
      some (otherEnd M.graph p, M.slots _ (reversePort M.graph p)) at he
    rw [hslot, hdst] at he
    exact ⟨w, M.slots w p, portStep_reverse M he, (hp w).trans (dite_eq_right hn), rfl⟩

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) (b : V → BaseAlphabet N)

theorem treeView_port {v : V} (p : M.graph.Port v) :
    (PortView.actual M.slots b 1 v).2 (M.slots v p) =
      some (M.slots _ (reversePort M.graph p), b (otherEnd M.graph p)) := by
  simp only [PortView.actual, portStep_port, Option.map_some]
  rfl

theorem treeView_slot {v : V} {i j : Fin 4} {a : BaseAlphabet N}
    (h : (PortView.actual M.slots b 1 v).2 i = some (j,a)) :
    ∃ p : M.graph.Port v, M.slots v p = i ∧ M.slots _ (reversePort M.graph p) = j ∧
      b (otherEnd M.graph p) = a := by
  classical
  by_cases hi : ∃ p : M.graph.Port v, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    rw [treeView_port] at h
    exact ⟨p,rfl, congrArg Prod.fst (Option.some.inj h), congrArg Prod.snd (Option.some.inj h)⟩
  · simp [PortView.actual, portStep_missing _ _ _ _ hi] at h

private theorem closerSlot_port {v : V} (p : M.graph.Port v) :
    closerSlot (PortView.actual M.slots b 1 v) (M.slots v p) ↔
      vertexVal (b (otherEnd M.graph p)) .distance < vertexVal (b v) .distance := by
  constructor
  · rintro ⟨j,a,h,ha⟩
    rw [treeView_port] at h
    obtain rfl : b (otherEnd M.graph p) = a := congrArg Prod.snd (Option.some.inj h)
    exact ha
  · exact fun h => ⟨_,_,treeView_port M b p,h⟩

private theorem port_of_adjacency {v w : V} (h : (underlying M.graph.tail M.graph.head).Adj v w) :
    ∃ p : M.graph.Port v, otherEnd M.graph p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e,false),ht⟩,hh⟩
  · exact ⟨⟨(e,true),ht⟩,hh⟩

private theorem adjacency_of_port {v : V} (p : M.graph.Port v) (hne : v ≠ otherEnd M.graph p) :
    (underlying M.graph.tail M.graph.head).Adj v (otherEnd M.graph p) := by
  obtain ⟨⟨e, s⟩, rfl⟩ := p
  exact ⟨hne,e,by cases s <;> simp [otherEnd, PortGraph.vertex]⟩

theorem distanceParentTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, distanceParentTest (PortView.actual M.slots b 1 v)) ↔
      ∃ hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root
        (fun v => vertexVal (b v) .distance),
        ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v := by
  classical
  have hr (v : V) : (b v).1 = decide (v = M.root) := hroot v
  let d := fun v => vertexVal (b v) .distance
  constructor
  · intro h
    have zero (v : V) : d v = 0 ↔ v = M.root := by
      simpa [d,hr] using (show vertexVal (b v) .distance = 0 ↔ (b v).1 = true from (h v).1)
    have step {v w : V} (adj : (underlying M.graph.tail M.graph.head).Adj v w) : d v ≤ d w + 1 := by
      obtain ⟨p,rfl⟩ := port_of_adjacency M adj
      exact (h v).2.1 _ _ _ (treeView_port M b p)
    have select (v : V) (hv : v ≠ M.root) : ∃ p : M.graph.Port v,
        IsParentPort M.graph M.slotNat d v p ∧ vertexVal (b v) .parentPort = M.slotNat v p + 1 := by
      have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      rw [hr,decide_eq_false hv] at hc
      obtain ⟨i,⟨j,a,hij,hlt⟩, hcode, hmin⟩ := hc
      obtain ⟨p,rfl,-,rfl⟩ := treeView_slot M b hij
      exact ⟨p,⟨hlt,fun q hq => hmin _ ((closerSlot_port M b q).mpr hq)⟩, hcode⟩
    have hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d :=
      ⟨zero,fun ⦃_ _⦄ h => step h,fun v hv => by
        obtain ⟨p,⟨hlt,-⟩,-⟩ := select v hv
        exact ⟨_,adjacency_of_port M p (fun e => (ne_of_lt hlt) (congrArg d e.symm)),hlt⟩⟩
    refine ⟨hd, fun v => ?_⟩
    by_cases hv : v = M.root
    · have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      simpa [parentCode,hr,hv,PortView.actual] using hc
    · obtain ⟨p,hp,hc⟩ := select v hv
      rw [eq_canonicalParentPort _ _ _ hd _ hv p hp] at hc
      simpa [parentCode,hv] using hc
  · rintro ⟨hd,hp⟩ v
    refine ⟨?_,?_,?_⟩
    · change vertexVal (b v) .distance = 0 ↔ (b v).1 = true
      simpa [hr] using hd.zero v
    · intro i j a hij
      obtain ⟨p,-,-,rfl⟩ := treeView_slot M b hij
      by_cases he : v = otherEnd M.graph p
      · change d v ≤ d (otherEnd M.graph p) + 1
        rw [← he]
        omega
      · exact hd.step (adjacency_of_port M p he)
    · change (if (b v).1 then _ else _)
      rw [hr]
      split
      · rename_i hv
        have he : v = M.root := of_decide_eq_true hv
        simpa [parentCode,he,PortView.actual] using hp v
      · rename_i hv
        have he : v ≠ M.root := by simpa using hv
        let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v he
        have hs := canonicalParentPort_spec M.graph M.slotNat M.slotNat_injective hd v he
        refine ⟨M.slots v p,(closerSlot_port M b p).mpr hs.1,?_,?_⟩
        · change vertexVal (b v) .parentPort = M.slotNat v p + 1
          simpa [parentCode,he,p] using hp v
        · rintro k ⟨j,a,hka,hlt⟩
          obtain ⟨q,rfl,-,rfl⟩ := treeView_slot M b hka
          exact hs.2 q hlt

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open scoped Classical BigOperators

variable {N : ℕ}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (treeRecord b).distance)
  (hp : ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v)

local notation "P" => canonicalParent M.graph M.slotNat M.slotNat_injective hd
local notation "S" => canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd

private theorem childSlot_lt {w : V} (hw : w ≠ M.root) : S w < 4 := by
  rw [canonicalSiblingSlot_eq _ _ _ hd _ hw]
  exact (M.slots _ _).isLt

include hp in
private theorem childSum_actual (v : V) (keep : ℕ → Bool) (f : VertexField) :
    childSum (PortView.actual M.slots b 1 v) keep f =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => keep (S w)), vertexVal (b w) f := by
  let kids := treeChildren M.root P v
  let value (w : V) := vertexVal (b w) f
  let z := PortView.actual M.slots b 1 v
  have oneSlot (i : Fin 4) : (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0) =
      ∑ w ∈ kids, if S w = i.val then (if keep i.val then value w else 0) else 0 := by
    cases hc : childAt z i with
    | none =>
      symm
      apply Finset.sum_eq_zero
      intro w hw
      have hne : S w ≠ i.val := fun eq => by
        have := (childAt_actual_iff M b hd hp v i (b w)).mpr ⟨w,hw,eq,rfl⟩
        rw [hc] at this
        contradiction
      simp [hne]
    | some a =>
      obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      change S w = i.val at hs
      change w ∈ kids at hw
      rw [Finset.sum_eq_single w]
      · rw [ite_eq_left hs]
        rfl
      · intro u hu hne
        have hnu : S u ≠ i.val := by
          intro he
          obtain ⟨hu',hpu⟩ := (Finset.mem_filter.mp hu).2
          obtain ⟨hw',hpw⟩ := (Finset.mem_filter.mp hw).2
          exact hne (canonicalSiblingSlot_injective _ _ _ hd hu' hw' (hpu.trans hpw.symm) (he.trans hs.symm))
        simp [hnu]
      · exact fun h => False.elim (h hw)
  change (∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)) = _
  simp_rw [oneSlot]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  let i : Fin 4 := ⟨S w,childSlot_lt M b hd (Finset.mem_filter.mp hw).2.1⟩
  rw [Finset.sum_eq_single i]
  · simp [i,value]
  · intro j _ hj
    have hn : S w ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hn]
  · simp

include hp in
theorem subtreeTest_iff (f : VertexField) (weight : V → ℕ) :
    (∀ v, subtreeTest f (weight v) (PortView.actual M.slots b 1 v)) ↔
      SubtreeTotals M.root P weight (fun v => vertexVal (b v) f) := by
  simp only [subtreeTest, childSum_actual M b hd hp, SubtreeTotals]
  simp [PortView.actual]

include hp in
private theorem namesTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, namesTest (PortView.actual M.slots b 1 v)) ↔
      PreorderNames M.root P S (treeRecord b).size (treeRecord b).name := by
  have hr (v : V) : (b v).1 = true ↔ v = M.root := by
    rw [hroot]
    exact decide_eq_true_iff
  have he (v : V) (i : Fin 4) :
      childSum (PortView.actual M.slots b 1 v) (fun j => decide (j < i.val)) .subtreeSize =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => S w < i.val), (treeRecord b).size w := by
    rw [childSum_actual M b hd hp]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp
  constructor
  · intro h
    refine ⟨(h _).1 ((hr _).mpr rfl),fun w hw => ?_⟩
    let i : Fin 4 := ⟨S w,childSlot_lt M b hd hw⟩
    have hc := (childAt_actual_iff M b hd hp (P w) i (b w)).mpr
      ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,rfl⟩,rfl,rfl⟩
    have hn := (h _).2 i _ hc
    rw [he] at hn
    exact hn
  · intro h v
    refine ⟨fun hv => ?_,fun i a hc => ?_⟩
    · obtain rfl := (hr _).mp hv
      exact h.1
    · obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      obtain ⟨hn,rfl⟩ := (Finset.mem_filter.mp hw).2
      rw [he,← hs]
      exact h.2 w hn

omit hd hp in
theorem treeTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, treeTest (PortView.actual M.slots b 1 v)) ↔
      ∃ ht : M.NameChecks (treeRecord b),
        (∀ v, vertexVal (b v) .parentPort = parentCode M _ ht.distances v) ∧
        (treeRecord b).size M.root ≤ N := by
  constructor
  · intro h
    obtain ⟨hd,hp⟩ := (distanceParentTest_iff M b hroot).mp (fun v => (h v).1)
    have hs := (subtreeTest_iff M b hd hp .subtreeSize (fun _ => 1)).mp (fun v => (h v).2.1)
    have hn := (namesTest_iff M b hd hp hroot).mp (fun v => (h v).2.2.1)
    have hr : (b M.root).1 = true := by simp [hroot,RootedMap.typeAt]
    exact ⟨⟨hd,hs,hn⟩,hp,(h M.root).2.2.2 hr⟩
  · rintro ⟨ht,hp,hcap⟩
    have hdist := (distanceParentTest_iff M b hroot).mpr ⟨ht.distances,hp⟩
    have hs := (subtreeTest_iff M b ht.distances hp .subtreeSize (fun _ => 1)).mpr ht.sizes
    have hn := (namesTest_iff M b ht.distances hp hroot).mpr ht.names
    refine fun v => ⟨hdist v,hs v,hn v,fun hv => ?_⟩
    change (b v).1 = true at hv
    obtain rfl : v = M.root := by simpa [hroot,RootedMap.typeAt] using hv
    exact hcap

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open RootedMap (Certificate)

variable {N : ℕ}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {K : ℕ} {ε : ℝ} (b : V → BaseAlphabet N)

theorem unpack_checked (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v)) :
    ∃ hn : M.NameChecks (treeRecord b),
      ∀ K ε, RecordsValid ⟨_,hn.name_injective⟩ (candidatesOn M.graph.tail M.graph.head K ε)
        Finset.univ N (unpack M b).patch → M.CertificateChecks N K ε (unpack M b) := by
  obtain ⟨hn,hp,hcap⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  refine ⟨hn, fun K ε patch => ?_⟩
  obtain ⟨hf,-⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  let := M.graph.namedPortOrder ⟨_,hn.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have valid := decodeFace_valid _ _ _ _ ho hf
  have he (v : V) := tailCount_eq M b (fun w => (ht w).2) v
  have hm (v : V) := markedCount_eq M b (fun w => (ht w).2) ho.injective
    (f := (unpack M b).face) (fun p => (hf.hit _ _ _ _ p).symm) v
  have hE := (subtreeTest_iff M b hn.distances hp .subtreeEdges _).mp (fun v => (hs v).2.2.1)
  have hF := (subtreeTest_iff M b hn.distances hp .subtreeFaces _).mp (fun v => (hs v).2.2.2.1)
  have hr : (b M.root).1 = true := by rw [(ht _).1]; simp [RootedMap.typeAt]
  have heu := (hs M.root).2.2.2.2 hr
  refine ⟨hn,hcap,valid,?_,?_,?_,patch⟩
  · intro v
    simpa only [PortView.actual,he,unpack] using hE v
  · intro v
    simpa only [PortView.actual,hm,unpack] using hF v
  · change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if Fintype.card (M.graph.Port M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2
    change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if baseDegree (b M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2 at heu
    rwa [baseDegree_eq _ _ (ht _).2] at heu

theorem encode_unpack_eq (hN : 1 ≤ N) (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v))
    (h : M.CertificateChecks N K ε (unpack M b)) : M.encodeBase hN h = b := by
  obtain ⟨_,hp,_⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  obtain ⟨hf,hvac⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  funext v
  apply Prod.ext (ht v).1.symm
  apply Prod.ext (ht v).2.symm
  funext f
  apply Fin.ext
  cases f with
  | inl s =>
    cases s with
    | parentPort => exact (hp v).symm
    | _ => rfl
  | inr s =>
    rcases s with ⟨i,j⟩
    change M.portField (c := unpack M b) v i j = portVal (b v) i j
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rcases p with ⟨d,rfl⟩
      have he := hf.hit _ _ _ _ d
      cases j with
      | minimumVertex =>
        simpa [RootedMap.portField, slotFace_port, dartCode, unpack, decodeFace,
          atDart, selfKey, faceKey, treeRecord] using congrArg (fun k : FaceKey => (ofLex k).1) he
      | minimumPort =>
        simp only [RootedMap.portField, slotFace_port]
        exact congrArg (fun k : FaceKey => (ofLex k).2) he
      | forwardDistance =>
        simp only [RootedMap.portField, slotFace_port, unpack, decodeFace]
        rfl
    · cases j <;> simp [RootedMap.portField, slotFace_none _ _ _ _ _ _ hi, hvac _ _ hi]

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {N K : ℕ} {ε : ℝ} {c : RootedMap.Certificate V E}

theorem encode_starTest (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) :
    starTest (PortView.actual M.slots (M.encodeBase hN h) 1 v) := by
  let b := M.encodeBase hN h
  have ht : TypesAgree M b := fun _ => ⟨rfl,rfl⟩
  have hn : M.NameChecks (treeRecord b) := h.tree
  have hp (w : V) : vertexVal (b w) .parentPort = parentCode M _ hn.distances w := rfl
  have tree := (treeTest_iff M b (fun w => (ht w).1)).mpr ⟨hn,hp,h.cap⟩
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have hclaim (d : E × Bool) : atDart M b faceKey d = atDart M b selfKey (c.face d).1 := by
    change toLex (M.portField (c := c) _ _ .minimumVertex, M.portField (c := c) _ _ .minimumPort) = _
    simp only [RootedMap.portField,slotFace_port]
    rfl
  have hdist (d : E × Bool) :
      atDart M b (fun x i => portVal x i .forwardDistance) d = (c.face d).2 := by
    change M.portField (c := c) _ _ .forwardDistance = _
    simp only [RootedMap.portField,slotFace_port]
  have face : ∀ w, faceTest (PortView.actual M.slots b 1 w) := by
    apply (faceTest_iff M b (fun w => (ht w).2)).mpr
    refine ⟨?_,?_⟩
    · rw [funext hclaim,funext hdist]
      exact codedFaceEquations_of_valid _ _ ho h.face
    · intro w i hi f
      change M.portField (c := c) w i f = 0
      cases f <;> simp [RootedMap.portField,slotFace_none _ _ _ _ _ _ hi]
  have edgeWeights := tailCount_eq M b (fun w => (ht w).2)
  have faceWeights := markedCount_eq M b (fun w => (ht w).2) ho.injective hclaim
  refine ⟨tree v,face v,?_,?_,?_⟩
  · change subtreeTest .subtreeEdges (tailCount (b v)) (PortView.actual M.slots b 1 v)
    rw [edgeWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeEdges (edgeWeight M.graph)).mpr h.edges v
  · change subtreeTest .subtreeFaces (markedCount (b v)) (PortView.actual M.slots b 1 v)
    rw [faceWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeFaces (faceWeight M.graph c.face)).mpr h.faces v
  · intro hr
    have hroot : v = M.root := decide_eq_true_iff.mp hr
    subst v
    change (c.size M.root : ℤ) - c.edges M.root +
      (if baseDegree (b M.root) = 0 then 1 else c.faces M.root : ℕ) = 2
    rw [baseDegree_eq _ _ (ht _).2]
    exact h.euler

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize PlanarPatch

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ}

theorem pass_iff_encode (hN : 1 ≤ N) (z : V → Label N K) :
    (tests N K ε).Pass M z ↔ ∃ c : RootedMap.Certificate V E, ∃ h : M.CertificateChecks N K ε c,
      z = PortView.actual M.slots (M.encodeBase hN h) (2*K+2) := by
  rw [tests, MapLabelTests.pass_views_iff]
  constructor
  · rintro ⟨hz,hv⟩
    let b := fun v => (z v).1
    have he : z = PortView.actual M.slots b (2*K+2) := hz
    have ht : TypesAgree M b := fun v => (hv v).2
    have hs (v : V) : starTest (PortView.actual M.slots b 1 v) := by
      have h := (hv v).1.1
      rw [he, PortView.shorten_actual] at h
      exact h
    obtain ⟨hn,hcheck⟩ := unpack_checked M b ht hs
    have hp := (patchValid_actual_iff M b hn.name_injective K ε).mp
      (fun v => he ▸ (hv v).1.2)
    have hc := hcheck K ε hp
    exact ⟨unpack M b, hc, by rw [encode_unpack_eq M b hN ht hs hc]; exact he⟩
  · rintro ⟨c,h,rfl⟩
    let b := M.encodeBase hN h
    have hp := (patchValid_actual_iff M b h.tree.name_injective K ε).mpr h.patches
    refine ⟨rfl,fun v => ⟨⟨?_,hp v⟩,rfl,rfl⟩⟩
    change starTest (PortView.shorten _ (PortView.actual M.slots b (2*K+2) v))
    rw [PortView.shorten_actual]
    exact encode_starTest M hN h v

theorem pass_partition (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z)
    (hcand : M.HasCandidates K ε) :
    Function.Injective (fun v => vertexName (z v)) ∧
    (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
      (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
    ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨c,h,rfl⟩ := (pass_iff_encode M hN z).mp hz
  exact ⟨h.tree.name_injective, h.partition M hcand⟩

variable [DecidableEq E]

theorem pass_member (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z) :
    Fintype.card V ≤ N ∧ M.Spherical := by
  obtain ⟨_,h,_⟩ := (pass_iff_encode M hN z).mp hz
  exact h.member M

theorem existsUnique_passing (hN : 1 ≤ N) (hs : M.Spherical) (hcap : Fintype.card V ≤ N)
    (hcand : M.HasCandidates K ε) : ∃! z : V → Label N K, (tests N K ε).Pass M z := by
  obtain ⟨c,h,hu⟩ := M.existsUnique_certificate hcap hs hcand
  refine ⟨_,(pass_iff_encode M hN _).mpr ⟨c,h,rfl⟩,fun y hy => ?_⟩
  obtain ⟨c',h',rfl⟩ := (pass_iff_encode M hN y).mp hy
  cases hu c' h'
  rfl

theorem map_labels (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N →
      Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool)) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (M : RootedMap V E),
        ((∃ z, (tests N K ε).Pass M z) ↔ Fintype.card V ≤ N ∧ M.Spherical) ∧
        (Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z) ∧
        ∀ z, (tests N K ε).Pass M z →
          Function.Injective (fun v => vertexName (z v)) ∧
          (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
            (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
          ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
            patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨K,hK⟩ := uniform_spherical_candidates.{u,v} ε hε
  refine ⟨K,fun N hN => ⟨exists_full_view_encoding hN K,?_⟩⟩
  intro V E _ _ _ _ M
  have cand (hs : M.Spherical) : M.HasCandidates K ε :=
    hK V E M.graph M.num.rotation (underlying_connected_of_connectedFrom _ _ M.connected) hs M.degree
  have uniq (hcap : Fintype.card V ≤ N) (hs : M.Spherical) := existsUnique_passing M hN hs hcap (cand hs)
  exact ⟨⟨fun ⟨z,hz⟩ => pass_member M hN z hz, fun ⟨hcap,hs⟩ => (uniq hcap hs).exists⟩,uniq,
    fun z hz => pass_partition M hN z hz (cand (pass_member M hN z hz).2)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

theorem exists_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ N, 1 ≤ N → System N K ε := by
  obtain ⟨K,hK⟩ := map_labels.{0,0} ε hε
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨enc,check⟩ := hK N hN
  exact ⟨enc, fun M z hz => (check _ _ M).1.mp ⟨z,hz⟩,
    fun M => (check _ _ M).2.1, fun M => (check _ _ M).2.2⟩

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.localPortEquiv_symm_apply _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.single_direction _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {J I : Type*} (T : J → ReplacementTemplate)

namespace LocalRules

variable {T} (R : LocalRules (I := I) T)

variable {s h : ℕ} (code : RoleLabel T ↪ Bits h)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

variable {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)

section Contraction

variable {A : Type*} [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)

theorem Z_eq_accepted [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ c : MapClass N, ∑ z : {z // R.Accepts c.out.map z}, R.roleContraction c.out.map C z := by
  rw [DecoratedMaps.Z_eq_sum_valid_classes, ← DecoratedMaps.Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  apply Fintype.sum_equiv (R.acceptedEquiv code c.out.map C)
  intro z
  exact (R.decoratedContraction_role code c.out.map C z).symm

theorem Z_eq_role_classes [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ q : (R.acceptedFamily code C N).Class, R.acceptedWeight code C q := by
  rw [R.Z_eq_accepted code C, ← DecoratedMaps.Family.sum_valid_classes]
  rfl

end Contraction

theorem tensor_hasFormula {F X : Type*} [Field F] {W : ℕ} (hW : 1 ≤ W)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → MvPolynomial X F)
    (hC : ∀ a x, PlanarPatch.HasFormula W (C a x)) (θ : MapType) (d : Bits h)
    (x : Fin θ.degree.val → Bits s) : PlanarPatch.HasFormula W ((R.spec code C).tensor θ d x) := by
  change PlanarPatch.HasFormula W (R.entry code C θ d x)
  unfold entry
  split
  · dsimp only
    split
    · exact hC ..
    · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW
  · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph

open UniformDecorations ReplacementTemplate

namespace ShapeCatalogue

open ReplacementChoices
variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

theorem coefficient_hasFormula (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x) :
    PlanarPatch.HasFormula (2^(PatchShape.entryExponent K*(w+1))) (C.coefficient a x) :=
  (C.selected a.1).localTable_hasFormula ..

end ShapeCatalogue
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace GridPin

open PortGraph

variable {m n : ℕ}

theorem vertex_count (m n : ℕ) : Fintype.card (Vertex m n) = m*n + 2*(m+n) := by
  simp [Vertex]
  omega

theorem edge_count (m n : ℕ) : Fintype.card (Edge m n) = m*(n+1) + n*(m+1) := by
  simp [Edge]

end GridPin

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open PortGraph Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {m n : ℕ}

private theorem turn_cell (i : Fin m) (j : Fin n) (r : Fin 4) :
    (numbering m n).turn (dart (cell i j) r) = dart (cell i j) (finRotate 4 r) := by
  let v := cell i j
  let p := ports v r
  have h := (numbering m n).turn_port p
  change (numbering m n).turn p.val = _
  rw [h]
  change (((ports v) _) : (graph m n).Port v).val = _
  dsimp [Numbering.successor, numbering, p]
  simp only [Equiv.symm_apply_apply]
  apply congrArg (fun k : Fin 4 => dart (cell i j) k)
  apply Fin.ext
  exact rotate_cast (port_card v).symm r
where
  rotate_cast {a b : ℕ} (e : a = b) (i : Fin a) :
      (finRotate b (Fin.cast e i)).val = (finRotate a i).val := by subst b; rfl

private theorem face_boundary (i : Fin m) (j : Fin n) (r : Fin 4) :
    face m n (boundary i j r) = boundary i j (finRotate 4 r) := by
  fin_cases r
  · exact turn_cell i.succ j.castSucc 1
  · exact turn_cell i.succ j.succ 0
  · exact turn_cell i.castSucc j.succ 3
  · exact turn_cell i.castSucc j.castSucc 2

private theorem square_closed (i : Fin m) (j : Fin n) (x : Edge (m+1) (n+1) × Bool)
    (h : (face m n).SameCycle (boundary i j 0) x) : ∃ r, boundary i j r = x := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨finRotate 4 r, by rw [← face_boundary, hr, pow_succ', mul_apply]⟩

private theorem outside_ne (i : Fin m) (j : Fin n) (r : Fin 4) :
    boundary i j r ≠ outside m n := by
  fin_cases r <;> simp [boundary, dart, outside, hor, ver]

private theorem square_injective (i : Fin m) (j : Fin n) (i' : Fin m) (j' : Fin n) (r : Fin 4)
    (h : boundary i j r = boundary i' j' 0) : (i,j) = (i',j') := by
  fin_cases r <;> simp [boundary, dart, hor, ver] at h
  exact Prod.ext h.2 h.1

private theorem faces_lower (m n : ℕ) : (m*n+1 : ℕ) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by
  let f (a : Option (Fin m × Fin n)) := Quotient.mk (SameCycle.setoid (face m n)) (rep m n a)
  have hinj : Function.Injective f := by
    intro a b h
    have hcycle := Quotient.exact h
    rcases a with _ | ⟨i,j⟩ <;> rcases b with _ | ⟨i',j'⟩
    · rfl
    · obtain ⟨r,hr⟩ := square_closed i' j' _ (Equiv.Perm.SameCycle.symm hcycle)
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact congrArg some (square_injective _ _ _ _ _ hr)
  simpa using Nat.card_le_card_of_injective f hinj

theorem spherical (m n : ℕ) : (rooted m n).Spherical := by
  let ρ := (rooted m n).num.rotation
  have conn := PlanarPatch.underlying_connected_of_connectedFrom _ _ (connected m n)
  have comp : Nat.card (Quotient ρ.picture.components) = 1 :=
    ρ.picture_component_card conn
  have vert := ρ.picture_vertex_count (Rotation.nonempty_ports_of_connected conn)
  have low := faces_lower m n
  change ρ.picture.GenusZero
  apply le_antisymm ρ.picture.euler_le
  rw [comp, PictureMap.euler, vert, vertex_count, cycles_eq_card_classes,
    Fintype.card_prod, Fintype.card_bool, edge_count]
  push_cast
  have hh : ((m:ℤ)*n+1) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by exact_mod_cast low
  change (m:ℤ)*n+1 ≤ Nat.card (Quotient (SameCycle.setoid ρ.picture.face)) at hh
  change (m:ℤ)*n+1 ≤ Nat.card (VertexClasses ρ.picture.face) at hh
  ring_nf at hh ⊢
  omega

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open scoped BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

theorem contraction_eq_grid (E : Fin m → Fin n → Prop)
    (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (graph m n).contraction (A := fun _ => Bool) (table E left top) =
      IndependentSetGrid.contraction E left (fun _ _ => 1) top (fun _ _ => 1) := by
  classical
  unfold PortGraph.contraction IndependentSetGrid.contraction
  symm
  let : DecidableEq (Edge m n) := fun _ _ => Classical.propDecidable _
  refine Fintype.sum_equiv (assignments (m:=m) (n:=n)) _ _ ?_
  intro w
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, table,
    entry, mul_one, one_mul, PortGraph.atVertex, ports, Equiv.ofBijective_apply,
    dart, assignments,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  ac_rfl

theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    (graph m n).contraction (A := fun _ => Bool)
      (table E (fun i b => MvPolynomial.X (Sum.inl i,b)) (fun j b => MvPolynomial.X (Sum.inr j,b))) =
    IndependentSetGrid.polynomial (R := R) E :=
  (contraction_eq_grid _ _ _).trans (IndependentSetGrid.contraction_eq_polynomial _)

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace GridPin

open UniformDecorations PortGraph PlanarPatch

variable {m n : ℕ} {K : Type*} [Field K]

theorem bitTable_hasFormula (E : Fin m → Fin n → Prop) (v : Vertex m n)
    (x : (graph m n).Port v → Bits 1) : HasFormula 1 (bitTable (K := K) E v x) := by
  rcases v with ⟨i,_|_⟩ | (⟨j,_|_⟩ | ⟨i,j⟩)
  · apply HasFormula.input
  · simpa [bitTable, table, entry] using (HasFormula.const (I:=Vars m n) (1 : K))
  · apply HasFormula.input
  · simpa [bitTable, table, entry] using (HasFormula.const (I:=Vars m n) (1 : K))
  · simp only [bitTable, table, entry, IndependentSetGrid.crossing]
    split
    · simpa using (HasFormula.const (I := Vars m n) (1 : K))
    · simpa using (HasFormula.const (I := Vars m n) (0 : K))

theorem contraction_bitTable (E : Fin m → Fin n → Prop) :
    (graph m n).contraction (A := fun _ => Bits 1) (bitTable (K := K) E) =
      IndependentSetGrid.polynomial E := by
  rw [← contraction_eq_polynomial (R:=K)]
  unfold PortGraph.contraction
  let : DecidableEq (Edge m n) := fun _ _ => Classical.propDecidable _
  apply Fintype.sum_equiv ((Equiv.refl (Edge m n)).arrowCongr finTwoEquiv)
  intro x
  rfl

theorem pinBounds {h N : ℕ} (hN : 0 < N) (hh : h ≤ Nat.clog 2 (2*N)) :
    0 < width 1 h ∧ width 1 h ≤ pinConstant * Nat.clog 2 (2*N) ∧
      Fintype.card (Address (width 1 h)) * (2^h+1) ≤ 2^(pinConstant * Nat.clog 2 (2*N)) := by
  let L := Nat.clog 2 (2*N)
  let t := Nat.clog 2 (Fintype.card MapType)
  have hL : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hv : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.two_pow_pos h; omega
  have ht : Fintype.card MapType ≤ 2^t := Nat.le_pow_clog (by decide) _
  have hfixed := Nat.le_mul_of_pos_right (t+8*tagWidth+5) hL
  have hExp : t + 4*(width 1 h) + (h+1) ≤ pinConstant*L := by
    change h ≤ L at hh
    change _ ≤ (t+8*tagWidth+20)*L
    unfold width
    ring_nf at hfixed ⊢
    omega
  refine ⟨by unfold width; omega, by change _ ≤ pinConstant*L; omega, ?_⟩
  calc
    _ ≤ (2^t*2^(4*width 1 h))*2^(h+1) :=
      Nat.mul_le_mul ((card_address_le _).trans (Nat.mul_le_mul_right _ ht)) hv
    _ = 2^(t + 4*(width 1 h) + (h+1)) := by simp [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.choicesEquivClass_apply _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace GridPin

open UniformDecorations PortGraph

variable {V E W D K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {s : ℕ}

variable (H : RootedMap W D)
  (T : (v : W) → (H.graph.Port v → Bits s) → K)

theorem pinSpec_tensor_hasFormula {I F : Type*} [Field F]
    (T : (v : W) → (H.graph.Port v → Bits s) → MvPolynomial I F)
    {B : ℕ} (hB : 1 ≤ B) (hT : ∀ v x, PlanarPatch.HasFormula B (T v x))
    (θ : MapType) (d : Bits (Nat.clog 2 (Fintype.card W))) (x : Fin θ.degree.val → Bits s) :
    PlanarPatch.HasFormula B ((pinSpec H T).tensor θ d x) := by
  dsimp only [pinSpec]
  split
  · exact hT ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hB

variable [CommSemiring K]

private theorem valid_iff_iso (M : RootedMap V E) (d : V → Bits (Nat.clog 2 (Fintype.card W))) :
    (pinSpec H T).Valid (view M) d ↔ ∃ f : M.Iso H, ∀ v, d v = name W (f.vertex v) := by
  constructor
  · rintro ⟨hv,he⟩
    let f v := readName H (d v)
    have types (v : V) : M.typeAt v = H.typeAt (f v) := (hv v).2
    have edge (e : E) : ∃ e' : D, ∀ b, f (M.graph.vertex e b) = H.graph.vertex e' b ∧
        M.portNumber e b = H.portNumber e' b := by
      obtain ⟨e', ht, hnt, hh, hnh⟩ := he e
      exact ⟨e', fun b => by cases b <;> first | exact ⟨ht,hnt⟩ | exact ⟨hh,hnh⟩⟩
    choose g hg using edge
    exact ⟨isoOfLocal f g types (fun e b => (hg e b).1) (fun e b => (hg e b).2),
      fun v => (hv v).1.symm⟩
  · rintro ⟨f, hd⟩
    constructor
    · intro v
      change name W (readName H (d v)) = d v ∧ M.typeAt v = H.typeAt (readName H (d v))
      rw [hd, readName_name]
      exact ⟨rfl,typeAt_iso f v⟩
    · intro e
      refine ⟨f.edge e, ?_, f.number e false, ?_, f.number e true⟩
      · change readName H (d (M.graph.vertex e false)) = _
        rw [hd, readName_name, f.incidence]
      · change readName H (d (M.graph.vertex e true)) = _
        rw [hd, readName_name, f.incidence]

private theorem pinSpec_tensor_name (v : W) (x : H.graph.Port v → Bits s) :
    (pinSpec H T).tensor (H.typeAt v) (name W v) (fun i => x ((H.num v).symm i)) = T v x := by
  exact atName _ v (readName_name H v) x
where
  atName (d : Bits (Nat.clog 2 (Fintype.card W))) (v : W) (h : readName H d = v)
      (x : H.graph.Port v → Bits s) :
      (pinSpec H T).tensor (H.typeAt v) d (fun i => x ((H.num v).symm i)) = T v x := by
    subst v
    simp [pinSpec]
    apply congrArg (T _)
    funext p
    exact congrArg x ((H.num _).symm_apply_apply p)

private theorem eval_pinSpec_self : eval H (pinSpec H T).compiled =
    H.graph.contraction (A := fun _ => Bits s) T := by
  have valid (d : W → Bits (Nat.clog 2 (Fintype.card W))) :
      (pinSpec H T).Valid (view H) d ↔ d = name W := by
    rw [valid_iff_iso]
    constructor
    · rintro ⟨f,hf⟩
      obtain rfl : f = .refl H := Subsingleton.elim _ _
      exact funext hf
    · rintro rfl
      exact ⟨.refl H, fun _ => rfl⟩
  unfold eval
  rw [Spec.contraction_compiled]
  simp only [valid, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  unfold Spec.decoratedContraction
  congr 1
  exact funext fun v => funext fun x => pinSpec_tensor_name H T v x

theorem Z_pinSpec [DecidableEq D] {N : ℕ} (hN : Fintype.card W ≤ N) (hs : H.Spherical) :
    Z N _ (pinSpec H T).compiled = H.graph.contraction (A := fun _ => Bits s) T := by
  classical
  let c := H.toClass hN hs
  unfold Z
  rw [Finset.sum_eq_single c]
  · change classEval (Quotient.mk _ (H.toRep hN hs)) _ = _
    rw [classEval_mk, ← eval_iso (H.toRepIso hN hs)]
    exact eval_pinSpec_self H T
  · intro a _ hne
    rw [classEval_out]
    unfold eval
    rw [Spec.contraction_compiled]
    apply Finset.sum_eq_zero
    intro d _
    apply ite_eq_right_iff.mpr
    intro hv
    exfalso
    obtain ⟨f,_⟩ := (valid_iff_iso H T _ _).mp hv
    apply hne
    rw [← Quotient.out_eq a]
    exact (MapClass.eq_iff_iso a.out _).mpr ⟨f.trans (H.toRepIso hN hs)⟩
  · simp

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

theorem compressedVertexBound_succ {a : ℕ} (ha : 1 < a) (N j : ℕ) :
    compressedVertexBound a N (j+1) = max 1 (compressedVertexBound a N j / a) := by
  unfold compressedVertexBound
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  by_cases h : N / a ^ j = 0
  · simp [h, Nat.div_eq_of_lt ha]
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]

theorem compressedVertexBound_clog {a : ℕ} (ha : 1 < a) (N : ℕ) :
    compressedVertexBound a N (Nat.clog a N) = 1 :=
  max_eq_left (Nat.div_le_of_le_mul (by simpa using Nat.le_pow_clog ha N))

private theorem ten_pow_rounds_le {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N) :
    (10:ℝ)^Nat.clog a N ≤ 10 * (N:ℝ)^Real.logb a 10 := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg ha' hN')
  rw [Real.natCeil_logb_natCast] at h
  calc
    _ = (10:ℝ) ^ ((Nat.clog a N:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (10:ℝ) ^ (Real.logb a N + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 10), Real.rpow_one, mul_comm]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 10),
        Real.rpow_def_of_pos (zero_lt_one.trans_le hN')]
      congr 1
      unfold Real.logb
      ring

private theorem compressedWidth {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {L : ℕ}
    (hu : ∀ i, i < L → w (i+1) ≤ 10 * w i + B) (j : ℕ) (hj : j ≤ L) :
    w j + B ≤ (10:ℝ)^j * (w 0 + B) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hu j (by omega)
    have g := ih (by omega)
    rw [pow_succ]
    linarith only [h, g, hB]

theorem iterated_compression_size {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (w cost : ℕ → ℝ)
    (init : w 0 ≤ B * Real.log (2*N))
    (width : ∀ j, j < Nat.clog a N → w (j+1) ≤ 10 * w j + B * Real.log (2*N))
    (gates : ∀ j, j ≤ Nat.clog a N → cost j ≤ (2:ℝ)^(A * (w j + Real.log (2*N)))) :
    ∑ j ∈ Finset.range (Nat.clog a N + 1), cost j ≤
      (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) * ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let L := Nat.clog a N
  let P := (N:ℝ)^Real.logb a 10
  let b := Real.log (2*N)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 ≤ b := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ 2*N by linarith)
  have hP : 1 ≤ P := Real.one_le_rpow hN' (Real.logb_nonneg (by exact_mod_cast ha) (by norm_num))
  have hL := ten_pow_rounds_le ha hN
  change (10:ℝ)^L ≤ 10 * P at hL
  have hmax (j : ℕ) (hj : j ≤ L) : w j + b ≤ (20*B + 1) * (P*b) := by
    have hc := compressedWidth (mul_nonneg hB (hlog.le.trans hb)) width j hj
    have hi : (10:ℝ)^j ≤ 10*P := (pow_le_pow_right₀ (by norm_num) hj).trans hL
    have hh : (10:ℝ)^j * (w 0 + B*b) ≤ (10*P) * (2*B*b) := by
      apply (mul_le_mul_of_nonneg_left (show w 0 + B*b ≤ 2*B*b by linarith [init]) (by positivity)).trans
      exact mul_le_mul_of_nonneg_right hi (mul_nonneg (by positivity) (hlog.le.trans hb))
    change w j + B*b ≤ (10:ℝ)^j * (w 0 + B*b) at hc
    have hPb : b ≤ P*b := le_mul_of_one_le_left (hlog.le.trans hb) hP
    linarith only [hc, hh, hPb, mul_nonneg hB (hlog.le.trans hb)]
  let G := (2:ℝ) ^ (A * ((20*B + 1)*(P*b)))
  have allcost (j : ℕ) (hj : j < L+1) : cost j ≤ G :=
    (gates j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (hmax j (by omega)) hA))
  have hround : (L : ℝ) ≤ 10 / Real.log 2 * (P*b) := by
    have hn : (L:ℝ) ≤ (10:ℝ)^L := by exact_mod_cast (Nat.lt_pow_self (a := 10) (n := L) (by decide)).le
    apply (hn.trans hL).trans
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 10 * P by positivity)
    apply (le_div_iff₀ hlog).mpr at hh
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    ring
  calc
    _ ≤ ∑ _j ∈ Finset.range (L+1), G :=
      Finset.sum_le_sum fun j hj => allcost j (Finset.mem_range.mp hj)
    _ = ((L+1 : ℕ) : ℝ) * G := by simp
    _ ≤ (2:ℝ) ^ (L:ℝ) * G := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
      rw [Real.rpow_natCast]
      exact_mod_cast (show L+1 ≤ 2^L from Nat.lt_two_pow_self)
    _ ≤ (2:ℝ) ^ (10 / Real.log 2 * (P*b)) * G := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hround)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
      dsimp only [G]
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      change _ = (10 / Real.log 2 + A * (20*B+1)) * (P*b)
      ring

theorem planar_size_of_compression_step {a N W : ℕ} (ha : 1 < a) (hN : 1 ≤ N) (hW : 0 < W)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (cost : ℕ → ℕ → ℝ)
    (initial : (W : ℝ) ≤ B * Real.log (2*N))
    (base : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(A * (w + Real.log 2)))
    (step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      (w' : ℝ) ≤ 10*w + B * Real.log (2*n) ∧
      cost n w ≤ (2:ℝ)^(A * (w + Real.log (2*n))) + cost (max 1 (n/a)) w') :
    cost N W ≤ (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) *
      ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let n := compressedVertexBound a N
  have hpos (j : ℕ) : 1 ≤ n j := le_max_left _ _
  have hle (j : ℕ) : n j ≤ N := max_le hN (Nat.div_le_self _ _)
  have hlog (j : ℕ) : Real.log (2*n j) ≤ Real.log (2*N) :=
    Real.log_le_log (by positivity [show (0:ℝ) < n j by exact_mod_cast hpos j]) (by
      gcongr
      exact hle j)
  have hlogN : 0 ≤ Real.log (2*N) :=
    Real.log_nonneg (by
      have : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  let Width := {w : ℕ // 0 < w}
  have hs (j : ℕ) (w : Width) : ∃ v : Width, (v.val : ℝ) ≤ 10 * w.val + B * Real.log (2*N) ∧
      cost (n j) w.val ≤ (2:ℝ)^(A * (w.val + Real.log (2*N))) + cost (n (j+1)) v.val := by
    by_cases hj : 1 < n j
    · obtain ⟨v, hvpos, hv, hc⟩ := step (n j) w.val hj w.property
      refine ⟨⟨v, hvpos⟩, hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hlog j) hB) _), hc.trans ?_⟩
      rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j]
      gcongr
      · norm_num
      · exact hle j
    · have heq : n j = 1 := le_antisymm (by omega) (hpos j)
      have heq' : n (j+1) = 1 := by
        rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j, heq, Nat.div_eq_of_lt ha]
        rfl
      refine ⟨w, ?_, ?_⟩
      · nlinarith only [mul_nonneg hB hlogN, Nat.cast_nonneg (α := ℝ) w.val]
      · rw [heq, heq']
        linarith only [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (A * (w.val + Real.log (2*N)))]
  choose next hw hc using hs
  let v (j : ℕ) : Width := Nat.rec (motive := fun _ => Width) ⟨W,hW⟩ next j
  let w (j : ℕ) : ℕ := (v j).val
  let G (j : ℕ) := (2:ℝ)^(A * (w j + Real.log (2*N)))
  have hc' (j : ℕ) : cost (n j) (w j) ≤ G j + cost (n (j+1)) (w (j+1)) := hc j (v j)
  have total (j : ℕ) : cost N W ≤ ∑ i ∈ Finset.range j, G i + cost (n j) (w j) := by
    induction j with
    | zero => simp [n, compressedVertexBound, w, v, max_eq_right hN]
    | succ j ih =>
      have h := hc' j
      rw [Finset.sum_range_succ]
      linarith only [h, ih]
  let L := Nat.clog a N
  have hbase : cost (n L) (w L) ≤ G L := by
    rw [show n L = 1 from compressedVertexBound_clog ha N]
    apply (base _ (v L).property).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hA
    apply add_le_add_right
    apply Real.log_le_log (by norm_num)
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range L, G i + G L := (total L).trans (add_le_add_right hbase _)
    _ = ∑ i ∈ Finset.range (L+1), G i := (Finset.sum_range_succ ..).symm
    _ ≤ _ := iterated_compression_size ha hN A B hA hB (fun j => w j) G initial
      (fun j _ => hw j (v j)) (fun _ _ => le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

theorem bipartite_grid_size_le {u v n : ℕ} (h : u + v = n) :
    ((u * v + 2 * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n := by
  subst n
  push_cast
  nlinarith [sq_nonneg ((u : ℝ) - v)]

theorem exists_base_two_logb_ten_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, 2 ≤ a ∧ 2 * Real.logb a 10 < δ := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (2 * Real.log 10 / δ)
  obtain ⟨a, ha, hlarge⟩ := ((eventually_ge_atTop (2 : ℕ)).and hlog).exists
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  refine ⟨a, ha, ?_⟩
  rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ (Real.log_pos ha')]
  simpa only [Function.comp_apply, mul_comm δ] using (div_lt_iff₀ hδ).mp hlarge

theorem eventually_grid_exponent_lt {N : ℕ → ℕ} {p δ C : ℝ}
    (hp : 0 ≤ p) (hgap : 2 * p < δ) (hC : 0 < C)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n) :
    ∀ᶠ n : ℕ in atTop, C * (N n : ℝ) ^ p * Real.log (2 * N n) < (n : ℝ) ^ δ := by
  have hsmall := ((isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).const_mul_left
    (2 * C)).comp_tendsto tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ‖(n : ℝ) ^ (δ - 2 * p)‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  filter_upwards [hgrid, eventually_ge_atTop 8,
    hsmall.eventuallyLT_norm_of_eventually_pos hpos] with n hn h8 hlog
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast h8
  have hnpos : (0 : ℝ) < n := by linarith
  have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn.1
  have hN2 : 2 * (N n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [hn.2, mul_nonneg hnpos.le (sub_nonneg.mpr hn8)]
  have hN : (N n : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  have hNpow : (N n : ℝ) ^ p ≤ (n : ℝ) ^ (2 * p) := by
    convert Real.rpow_le_rpow hNpos.le hN hp using 1
    all_goals try with_reducible_and_instances rfl
    exact Real.rpow_natCast_mul hnpos.le 2 p
  have hNlog : Real.log (2 * (N n : ℝ)) ≤ 2 * Real.log n := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hNpos) hN2
  have hnlog := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
  change ‖2 * C * Real.log n‖ < ‖(n : ℝ) ^ (δ - 2 * p)‖ at hlog
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hlog
  calc
    C * (N n : ℝ) ^ p * Real.log (2 * N n)
        ≤ C * (N n : ℝ) ^ p * (2 * Real.log n) := by gcongr
    _ ≤ C * (n : ℝ) ^ (2 * p) * (2 * Real.log n) := by gcongr
    _ = (n : ℝ) ^ (2 * p) * (2 * C * Real.log n) := by ring
    _ < (n : ℝ) ^ (2 * p) * (n : ℝ) ^ (δ - 2 * p) :=
      mul_lt_mul_of_pos_left hlog (Real.rpow_pos_of_pos hnpos _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hnpos]; congr 1; ring

theorem grid_circuit_size_bounds_incompatible (N exactSize borderSize : ℕ → ℕ)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n)
    (hborder : ∀ᶠ n : ℕ in atTop, borderSize n ≤ exactSize n)
    (hupper : ∀ a : ℕ, 2 ≤ a → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (exactSize n : ℝ) ≤ (2 : ℝ) ^ (C * (N n : ℝ) ^ Real.logb a 10 * Real.log (2 * N n)))
    {δ : ℝ} (hδ : 0 < δ)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ (borderSize n : ℝ)) :
    False := by
  obtain ⟨a, ha, hgap⟩ := exists_base_two_logb_ten_lt hδ
  obtain ⟨C, hC, hsize⟩ := hupper a ha
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  have hne := eventually_grid_exponent_lt (Real.logb_nonneg ha' (by norm_num)) hgap hC hgrid
  obtain ⟨n, hn, hl, hb, hu⟩ := (hne.and (hlower.and (hborder.and hsize))).exists
  have hbe : (borderSize n : ℝ) ≤ (exactSize n : ℝ) := by exact_mod_cast hb
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hn).not_ge
    (hl.trans (hbe.trans hu))

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Filter MvPolynomial

noncomputable section

theorem degreeBorderSize_le_program {F σ : Type*} [Field F] [Infinite F]
    (d : ℕ) {r : ℕ} (p : Program F σ r) (o : Fin r) :
    degreeBorderSize d (registerPolynomial p o) ≤ p.cost := by
  apply (degreeBorderSize_le_iff ..).mpr
  apply (circuitClosure_map_iff (K := F) (L := AlgebraicClosure F) d p.cost _).mpr
  exact zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, rfl⟩

theorem independentSetGrid_contradiction {F : Type*} [Field F] [Infinite F]
    (m k : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n)
    (compress : ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (IndependentSetGrid.polynomial (R := F) (E n))) : False := by
  let N (n : ℕ) := m n * k n + 2*n
  let size (n : ℕ) := degreeBorderSize n (IndependentSetGrid.polynomial (R := F) (E n))
  apply grid_circuit_size_bounds_incompatible N size size _ (Eventually.of_forall fun _ => le_rfl) _ hδ lower
  · filter_upwards [order, eventually_ge_atTop 1] with n h hn
    exact ⟨by dsimp [N] <;> positivity, bipartite_grid_size_le h⟩
  · intro a ha
    obtain ⟨b, hgrid⟩ := compress a ha
    let C := 10 / Real.log 2 + b.gateConstant * (20*b.widthConstant + 1)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC : 0 < C := add_pos_of_pos_of_nonneg (div_pos (by norm_num) hlog)
      (mul_nonneg b.gate_nonneg (by linarith [b.width_nonneg]))
    refine ⟨C + b.pinConstant + (Real.log 2)⁻¹,
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hC b.pin_nonneg) (inv_nonneg.mpr hlog.le), ?_⟩
    filter_upwards [hgrid, eventually_ge_atTop 1] with n hg hn
    obtain ⟨W, hWpos, hW, r, p, o, hp, hc⟩ := hg
    rw [IndependentSetGrid.contraction_eq_polynomial] at hp
    have hz : (size n:ℝ) ≤ p.cost := by
      change (degreeBorderSize n _ : ℝ) ≤ p.cost
      rw [← hp]
      exact_mod_cast degreeBorderSize_le_program n p o
    have hN : 1 ≤ N n := by dsimp [N]; omega
    let ℓ := Real.log (2 * N n)
    let P := ((N n : ℝ)^Real.logb a 10) * ℓ
    have hℓ : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by
      have : (1:ℝ) ≤ N n := by exact_mod_cast hN
      linarith)
    have hP : ℓ ≤ P := le_mul_of_one_le_left (hlog.le.trans hℓ)
      (Real.one_le_rpow (by exact_mod_cast hN) (Real.logb_nonneg (by exact_mod_cast (show 1 < a from ha)) (by norm_num)))
    have ne : 0 ≤ P := (hlog.le.trans hℓ).trans hP
    have hbnd : b.cost (N n) W ≤ (2:ℝ)^(C*P) :=
      planar_size_of_compression_step ha hN hWpos b.gate_nonneg b.width_nonneg b.cost hW b.finalCost b.step
    have hpin : b.pinConstant * ℓ ≤ (C + b.pinConstant)*P := by
      linarith only [mul_le_mul_of_nonneg_left hP b.pin_nonneg, mul_nonneg hC.le ne]
    have htab : C*P ≤ (C+b.pinConstant)*P := by linarith only [mul_nonneg b.pin_nonneg ne]
    have h1 : 1 ≤ (Real.log 2)⁻¹ * P := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog, one_mul]
      exact hℓ.trans hP
    calc
      (size n : ℝ) ≤ (2:ℝ)^(b.pinConstant*ℓ) + b.cost (N n) W := hz.trans hc
      _ ≤ 2 ^ ((C + b.pinConstant)*P) + 2 ^ ((C + b.pinConstant)*P) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpin)
        (hbnd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) htab))
      _ = 2 ^ ((C + b.pinConstant)*P + 1) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [mul_assoc]
        change _ ≤ (C + b.pinConstant + (Real.log 2)⁻¹)*P
        linarith only [h1]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.choicesEquivClass_apply _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace UniformDecorations

open MvPolynomial PortGraph PlanarPatch Arithmetic Arithmetic.RecursiveBlock
open scoped BigOperators Classical

variable {F : Type*} [Field F]

@[simp] theorem bind₁_Zpoly {I : Type*} {w : ℕ} (U : Address w → MvPolynomial I F) (N : ℕ) :
    bind₁ U (Zpoly N w) = Z N w (fun θ x => U ⟨θ,x⟩) := by
  simp only [Zpoly, Z, map_sum, classEval_out, eval, contraction, map_prod,
    View.localize, bind₁_X_right]

private theorem sum_formula {I L : Type*} [Fintype L] {W : ℕ} (hW : 1 ≤ W)
    (p : L → MvPolynomial I F) (hp : ∀ j, HasFormula W (p j)) :
    HasFormula ((Fintype.card L+1)*W) (∑ j, p j) := by
  let e := (Fintype.equivFin L).symm
  rw [← Equiv.sum_comp e p]
  exact HasFormula.finSum hW (fun j => hp (e j))

private theorem prod_formula {I : Type*} {n W : ℕ} (hW : 1 ≤ W)
    (p : Fin n → MvPolynomial I F) (hp : ∀ j, HasFormula W (p j)) :
    HasFormula ((n+1)*W) (∏ j, p j) := by
  induction n with
  | zero => simpa using (HasFormula.const (I := I) (1 : F)).mono hW
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact ((hp 0).mul (ih _ (fun i => hp i.succ))).mono (by nlinarith)

private theorem classEval_one_formula (w : ℕ) (M : MapClass 1) :
    HasFormula (2 * (2^(2*w) + 1))
      (classEval M (fun θ (x : Fin θ.degree.val → Bits w) => X (R := F) (⟨θ,x⟩ : Address w))) := by
  let r := M.out
  have hv : r.vertexCount.val ≤ 1 := Nat.le_of_lt_succ r.vertexCount.isLt
  have he : r.edgeCount.val ≤ 2 := Nat.le_of_lt_succ r.edgeCount.isLt
  let : DecidableEq (Fin r.edgeCount.val) := Classical.decEq _
  rw [classEval_out]
  unfold eval contraction
  apply (sum_formula (W := 2) (by decide) _ (fun x => ?_)).mono
  · change (Fintype.card (Fin r.edgeCount.val → Bits w) + 1) * 2 ≤ _
    simp only [Bits, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    have hle : 2 ^ (w * r.edgeCount.val) ≤ 2 ^ (2 * w) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_left w he])
    omega
  · exact (prod_formula (W := 1) (by decide) _ (fun _ => HasFormula.input _)).mono (by omega)

theorem Zpoly_one_cost (w : ℕ) :
    polynomialProgramCost (Zpoly (F := F) 1 w) ≤
      2 ^ ((Fintype.card (MapClass 1) + 4) * (w+1)) := by
  obtain ⟨e, he, hc⟩ := sum_formula (F := F) (W := 2*(2^(2*w)+1)) (by exact Nat.mul_pos (by decide) (Nat.succ_pos _)) _ (classEval_one_formula w)
  let q := Family.expressions (fun _ : Unit => e)
  have hh := familyPolynomial_expressions (fun _ : Unit => e) ()
  change registerPolynomial q.program (q.output ()) = _ at hh
  have bound : polynomialProgramCost (Zpoly (F := F) 1 w) ≤ e.cost := by
    have h : registerPolynomial q.program (q.output ()) = Zpoly 1 w := hh.trans he
    have hh := polynomialProgramCost_le q.program (q.output ())
    rw [h] at hh
    change polynomialProgramCost _ ≤ q.cost at hh
    simpa [q, Family.cost_expressions] using hh
  apply (bound.trans ((Nat.le_succ _).trans hc)).trans
  let H := Fintype.card (MapClass 1)
  have h₁ : H+1 ≤ 2^H := Nat.lt_two_pow_self
  have h₂ : 2^(2*w)+1 ≤ 2^(2*w+1) := by rw [pow_succ]; have := Nat.two_pow_pos (2*w); omega
  calc
    (H+1)*(2*(2^(2*w)+1)) ≤ 2^H*(2*2^(2*w+1)) := by gcongr
    _ = 2^(H + (1 + (2*w+1))) := by simp only [pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [H] <;> nlinarith)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace GridPin

open UniformDecorations Arithmetic.RecursiveBlock

variable {K : Type*} [Field K]

theorem pinCircuit {V D I : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (H : PortGraph.RootedMap V D) {N : ℕ} (hc : Fintype.card V ≤ N) (hs : H.Spherical)
    (T : (v : V) → (H.graph.Port v → Bits 1) → MvPolynomial I K)
    (hT : ∀ v x, PlanarPatch.HasFormula 1 (T v x)) :
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K I (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        H.graph.contraction (A:=fun _ => Bits 1) T =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  let h := Nat.clog 2 (Fintype.card V)
  let S := pinSpec H T
  have hN : 0 < N := (Fintype.card_pos_iff.mpr ⟨H.root⟩).trans_le hc
  have hh : h ≤ Nat.clog 2 (2*N) := Nat.clog_mono_right _ (hc.trans (by omega))
  obtain ⟨hwpos, hw, hcost⟩ := pinBounds hN hh
  obtain ⟨p, heval, hp⟩ := S.compile_family (W:=1) le_rfl
    (pinSpec_tensor_hasFormula H T le_rfl hT)
  refine ⟨width 1 h, hwpos, hw, p, ?_, ?_⟩
  · exact (by simpa only [mul_one] using hp : p.cost ≤ Fintype.card (Address (width 1 h)) * (2^h+1)).trans hcost
  · calc
      H.graph.contraction (A:=fun _ => Bits 1) T = Z N (width 1 h) S.compiled := (Z_pinSpec H T hc hs).symm
      _ = Z N (width 1 h) (fun θ a => familyPolynomial p ⟨θ,a⟩) := by
        apply congrArg (Z N (width 1 h))
        funext θ a
        exact (heval ⟨θ,a⟩).symm
      _ = _ := (bind₁_Zpoly (familyPolynomial p) N).symm

theorem initialPin {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (E : Fin m → Fin n → Prop) :
    let N := m*n + 2*(m+n)
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K (Vars m n) (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        IndependentSetGrid.polynomial (R := K) E =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨W, hpos, hw, p, hc, he⟩ := pinCircuit (rooted m n) (vertex_count _ _).le
    (spherical m n) (bitTable (K := K) E) (bitTable_hasFormula E)
  exact ⟨W, hpos, hw, p, hc, (contraction_bitTable E).symm.trans he⟩

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical
namespace IndependentSetGrid

open PlanarPatch MvPolynomial Filter

variable {m n : ℕ}

theorem polynomial_edgeless {R : Type*} [CommSemiring R] {E : Fin m → Fin n → Prop}
    (h : ∀ i j, ¬E i j) :
    polynomial (R := R) E = ∏ v : Fin m ⊕ Fin n, (X (v,false) + X (v,true)) := by
  have hi (b : Bits m n) : Independent E b := fun i j he => (h i j he).elim
  rw [polynomial, generatingSum, Fintype.prod_sum_type]
  simp only [hi, ite_true, if_true, Fintype.sum_prod_type]
  calc
    _ = (∑ b : Fin m → Bool, ∏ i, X (R := R) (Sum.inl i,b i)) *
        ∑ b : Fin n → Bool, ∏ j, X (R := R) (Sum.inr j,b j) :=
      (Fintype.sum_mul_sum _ _).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => X (R := R) (Sum.inl (β := Fin n) i,b)),
        ← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => X (R := R) (Sum.inr (α := Fin m) j,b))]
      simp [add_comm]

variable {F : Type*} [Field F]

private theorem pairProduct_formula {I : Type*} (r : ℕ) (v : Fin r → I) :
    HasFormula (2*r+1)
      (∏ i, (X (R := F) (v i,false) + X (v i,true))) := by
  induction r with
  | zero => simpa using HasFormula.const (I := I × Bool) (1 : F)
  | succ r ih =>
    rw [Fin.prod_univ_succ]
    exact (((HasFormula.input (F := F) (v 0,false)).add
      (HasFormula.input (v 0,true))).mul (ih (fun i => v i.succ))).mono (by omega)

theorem programCost_edgeless {E : Fin m → Fin n → Prop} (h : ∀ i j, ¬E i j) :
    polynomialProgramCost (polynomial (R := F) E) ≤ 2*(m+n) := by
  rw [polynomial_edgeless h]
  let L := Fin m ⊕ Fin n
  let e := (Fintype.equivFin L).symm
  have hprod := pairProduct_formula (F := F) (Fintype.card L) e
  rw [Equiv.prod_comp e (fun v => X (R := F) (v,false) + X (v,true))] at hprod
  obtain ⟨P,hP,hC⟩ := hprod
  have bound := polynomialProgramCost_le P.compile.program P.compile.output
  rw [registerPolynomial_compile, hP, P.compile.cost_eq] at bound
  have hc : Fintype.card L = m+n := by simp [L]
  rw [hc] at hC
  exact bound.trans (by omega)

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial PlanarPatch
open scoped BigOperators Classical NNReal

noncomputable section
variable {F : Type*} [Field F]

theorem build_compression_round {n m w s h A B : ℕ} (hn : 0 < n) (hw : 0 < w)
    (S : Spec (MvPolynomial (Address w) F) s h) (hs : s ≤ 8*w)
    (hh : h ≤ w + A * Nat.clog 2 (2*n))
    (hform : ∀ θ d x, HasFormula (2^(B*(w+1))) (S.tensor θ d x))
    (heq : Zpoly n w = Z m (width s h) S.compiled) :
    let D := 2*A + 16
    let C := 49 + 4*D + A + B
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'),
        p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly m w') := by
  let L := Nat.clog 2 (2*n)
  let D := 2*A+16
  let C := 49+4*D+A+B
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hwidth : width s h ≤ 10*w + D*L := by
    rw [width_eq]
    change h ≤ w + A*L at hh
    dsimp [D]
    nlinarith
  obtain ⟨p, hp, hcost⟩ := S.compile_family (W := 2^(B*(w+1))) (Nat.one_le_pow _ _ (by decide)) hform
  refine ⟨width s h, by rw [width_eq]; omega, ?_, p, ?_, ?_⟩
  · have hDC : D ≤ C := by dsimp [C]; omega
    exact hwidth.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hDC) _)
  · have hcard := card_address_le (width s h)
    rw [card_mapType] at hcard
    have hc₁ : 62 ≤ (2:ℕ)^6 := by decide
    have hbit : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.two_pow_pos h; omega
    have htotal := Nat.mul_le_mul (hcard.trans (Nat.mul_le_mul_right _ hc₁))
      (Nat.mul_le_mul_right (2^(B*(w+1))) hbit)
    apply hcost.trans (htotal.trans ?_)
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change h ≤ w + A*L at hh
    change _ ≤ C*(w+L)
    dsimp [C]
    nlinarith only [hwidth, hh, Nat.mul_le_mul_left B hL, hL, hw,
      Nat.zero_le (D*w), Nat.zero_le (A*w), Nat.zero_le (49*L)]
  · rw [heq, bind₁_Zpoly]
    apply congrArg (Z m (width s h))
    funext θ x
    exact (hp ⟨θ,x⟩).symm

end
end UniformDecorations

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate PlanarPatch Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

theorem exists_positive_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → System n K ε := by
  obtain ⟨K, h⟩ := exists_systems ε hε
  let M := GridPin.rooted 0 0
  have hsize : Fintype.card (GridPin.Vertex 1 1) ≤ 5 := by rw [GridPin.vertex_count]
  obtain ⟨z, hz, _⟩ := (h 5 (by decide)).unique M hsize (GridPin.spherical 0 0)
  have hbound := ((h 5 (by decide)).partition_checks M z hz).2.1 M.root
  have hm : M.root ∈ RootedMap.patchFiber (fun x => MapLabels.patchName (z x)) M.root := by
    simp [RootedMap.patchFiber]
  exact ⟨K, (Finset.card_pos.mpr ⟨_,hm⟩).trans_le hbound.2, h⟩

theorem circuit_of_role_classes {F : Type*} [Field F] {K a n w c b B : ℕ} {ε : ℝ}
    (hn : 0 < n) (hw : 0 < w)
    (L : Checked n K ε → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hr : ∀ j, Fintype.card (T j).Role ≤ b)
    (R : LocalRules (I := ℕ) T)
    (value : (v : RoleLabel T) → (RolePort T v → Bits (8*w)) → MvPolynomial (Address w) F)
    (hform : ∀ v x, HasFormula (2^(B*(w+1))) (value v x))
    (identity : let code := roleCode T (checked_role_card hn L hL T hr)
      Zpoly n w = ∑ x : (R.acceptedFamily code value (max 1 (n/a))).Class,
        R.acceptedWeight code value x) :
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + roundConstant K c b B * Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(roundConstant K c b B*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  let A := recordExponent K + c + b
  let code := roleCode T (checked_role_card hn L hL T hr)
  have heq := R.Z_eq_role_classes code value (max 1 (n/a))
  exact build_compression_round (A := A) (B := B) hn hw (R.spec code value) le_rfl le_rfl
    (R.tensor_hasFormula code (Nat.one_le_pow _ _ (by decide)) value hform) (identity.trans heq.symm)

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ShapeCatalogue

open UniformDecorations ReplacementTemplate ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial

variable {F : Type} [Field F] {K n w c a : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c)

theorem circuit (hn : 0 < n) (hw : 0 < w)
    (mass : Zpoly n w =
      ∑ q : ((C.rules n ε).acceptedFamily (C.encodeRole n hn ε) C.coefficient (max 1 (n/a))).Class,
        (C.rules n ε).acceptedWeight (C.encodeRole n hn ε) C.coefficient q) :
    let d := roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K)
    ∃ w', 0 < w' ∧ w' ≤ 10*w+d*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(d*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') :=
  circuit_of_role_classes hn hw C.listLength C.listLength_le C.templates C.role_bound
    (C.rules n ε) C.coefficient C.coefficient_hasFormula mass

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.LocalRules
open UniformDecorations
variable {J I B V E : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
    {s h N : ℕ} (code : RoleLabel T ↪ Bits h) [CommSemiring B]
    (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → B)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (hz : R.Accepts M z)

theorem acceptedRep_weight :
    R.acceptedWeight code coefficient ((R.acceptedFamily code coefficient N).classOf
      (R.acceptedRep code coefficient M cap hs z hz)) = R.roleContraction M coefficient ⟨z,hz⟩ := by
  let f := M.toRepIso cap hs
  let a := R.acceptedRep code coefficient M cap hs z hz
  change R.roleContraction a.1.map coefficient a.2 = _
  refine (R.decoratedContraction_role code a.1.map coefficient a.2).symm.trans ?_
  refine Eq.trans ?_ (R.decoratedContraction_role code M coefficient ⟨z,hz⟩)
  symm
  apply (R.spec code coefficient).decoratedContraction_iso f
  exact fun v => congrArg code (R.acceptedRep_role code coefficient M cap hs z hz v)

end PortGraph.ReplacementTemplate.LocalRules

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical BigOperators

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J]
variable (C : StubPairing S) {R : Type*} [CommSemiring R] {q D : ℕ}

theorem sum_boundary_castLE (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, U j (fun s => (x (C.ends.symm ⟨j,s⟩).1).castLE hq) := by
  symm
  let emb (x : C.Wire → Fin q) (e : C.Wire) := (x e).castLE hq
  apply Fintype.sum_of_injective emb
  · intro x y h
    funext e
    exact Fin.castLE_injective hq (congrFun h e)
  · intro y hy
    have hex : ∃ e, q ≤ (y e).val := by
      by_contra! h
      exact hy ⟨fun e => ⟨(y e).val,h e⟩,rfl⟩
    obtain ⟨e,he⟩ := hex
    let p := C.ends (e,false)
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    apply hzero p.1 _ p.2
    simpa [p] using he
  · intro x
    rfl

theorem sum_boundary_eq_original (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (V : (j : J) → (S j → Fin q) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0)
    (hlegal : ∀ j x, U j (fun s => (x s).castLE hq) = V j x) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, V j (fun s => x (C.ends.symm ⟨j,s⟩).1) := by
  rw [C.sum_boundary_castLE hq U hzero]
  exact Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun j _ =>
    hlegal j (fun s => x (C.ends.symm ⟨j,s⟩).1)))

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchRecord.mem_occurrence _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.bind₁_Zpoly _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {O J I A : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] {s : ℕ}

namespace Forward

variable (tag : O ↪ J) (P : StubPairing (fun i => (T (tag i)).Stub))
local notation "G" => graph tag P
local notation "L" => label (T := T) tag

private theorem read_outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    portRole tag P ⟨i,v⟩ (outsidePort tag P i b) = tagPort T (tag i) v (.inr b) := by
  apply Subtype.ext
  change Sum.inr (liftTag tag (fun j => (T j).Stub) (P.ends (P.ends.symm ⟨i,b.1⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem contraction_eq_openValues [Fintype O] [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (read : (v : StubPairing.Vertex (pieces (T := T) tag)) → (G).Port v ≃ RolePort T (L v))
    (hread : ∀ v p, read v p = portRole tag P v p) :
    (G).contraction (A := fun _ => Bits s) (fun v a => C (L v) (a ∘ (read v).symm)) =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  unfold contraction openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let eqv := splitWireValues tag P (Bits s)
  refine Finset.sum_nbij' eqv eqv.symm (fun _ _ => by simp) (fun _ _ => by simp)
    (fun a _ => eqv.symm_apply_apply a) (fun x _ => eqv.apply_symm_apply x) ?_
  intro a _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (C ⟨tag i,v⟩)
  funext p
  obtain ⟨p,rfl⟩ := (localPortEquiv T ⟨tag i,v⟩).symm.surjective p
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  cases p with
  | inl d =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inl d)) = insidePort tag P i d :=
      (read ⟨i,v⟩).symm_apply_eq.mpr (hread ⟨i,v⟩ (insidePort tag P i d)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he
  | inr b =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inr b)) = outsidePort tag P i b :=
      (read ⟨i,v⟩).symm_apply_eq.mpr
        ((hread ⟨i,v⟩ _).trans (read_outsidePort tag P i b)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he

variable [Fintype O] [DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]

theorem roleContraction_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (root : StubPairing.Vertex (pieces (T := T) tag)) (num : (G).Numbering)
    (degree : ∀ v, Fintype.card ((G).Port v) ≤ 4) (connected : (G).ConnectedFrom root)
    (slot : ∀ v p, (num v p).val = (R.slot _ (portRole tag P v p)).val) :
    let M : RootedMap _ _ := ⟨G,root,num,degree,connected⟩
    ∀ hz : R.Accepts M L, R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  intro M hz
  let hv := hz.2.2.choose
  apply contraction_eq_openValues tag P C (fun v => Equiv.ofBijective _ (readPort_bijective hv v))
  intro v p
  apply (R.slot (L v)).injective
  exact (readPort_spec hv p).1.trans (Fin.ext (slot v p))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
private theorem slot_eq_endNumber (slot : Numbering T) {a : RoleLabel T} (p : RolePort T a) :
    slot a p = endNumber slot p.val := by rcases p with ⟨p,rfl⟩; rfl

theorem mapWeight_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) : R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  obtain ⟨g,root,num,degree,connected⟩ := M
  change g = G at src
  subst g
  refine roleContraction_eq_openValues tag P R C root num degree connected ?_ hz
  rintro _ ⟨⟨e,b⟩,rfl⟩
  rw [slot_eq_endNumber]
  exact ports e b

theorem mapWeight_eq_oldWidthValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hzero : ∀ i y b, q ≤ (y b).val → (T (tag i)).graph.openValue (T (tag i)).attach
      (roleTable C (tag i)) y = 0)
    (hlegal : ∀ i x, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i))
      (fun b => (x b).castLE hq) = term i x) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) :=
  (mapWeight_eq_openValues tag P R C M src ports hz).trans
    (P.sum_boundary_eq_original hq _ term hzero hlegal)

theorem mapWeight_of_paddedTerms [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hpad : ∀ i y, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i)) y =
      padStubs (term i) y) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  apply mapWeight_eq_oldWidthValues tag P R C M src ports hz hq term
  · intro i y b hb
    rw [hpad]
    exact dite_eq_right (fun h => (h b).not_ge hb)
  · intro i x
    rw [hpad, padStubs_castLE]

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {N K w c : ℕ} {ε : ℝ} {F : Type} [Field F] (C : ShapeCatalogue F K w c)

theorem roleTable_coefficient (j : C.Tag N ε) :
    roleTable C.coefficient j = (C.selected j).localTable :=
  roleTable_roleCoefficient (T := C.templates) (fun j => (C.selected j).localTable) j

variable (S : System N K ε) (M : MapRep N) (v : (S.family C.Index).Label M)

local notation "tg" => S.choiceTag C.Index v
local notation "templatesForMap" => C.templates (N:=N) (ε:=ε)
local notation "pieces" => Forward.pieces (T := templatesForMap) tg

theorem mapWeight_eq_choiceValue
    [DecidableEq (StubPairing.Vertex pieces)]
    (H : RootedMap (StubPairing.Vertex pieces) ((S.pairing M).Edge pieces))
    (src : H.graph = Forward.graph (T := templatesForMap) tg (S.pairing M))
    (ports : ∀ e b, H.portNumber e b =
      (endNumber (C.rules N ε).slot (Forward.namedEnd (T := templatesForMap) tg (S.pairing M) (e,b))).val)
    (pass : (C.rules N ε).Accepts H (Forward.label (T := templatesForMap) tg)) :
    (C.rules N ε).roleContraction H C.coefficient ⟨Forward.label tg,pass⟩ =
      S.choiceValue M C.Index C.termValue v := by
  apply Forward.mapWeight_of_paddedTerms (T := templatesForMap) tg (S.pairing M) (C.rules N ε) C.coefficient
    H src ports pass (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w))
    (fun i => C.termValue (S.checked M i) (v i))
  intro i x
  exact (congrArg (fun U => (C.templates (tg i)).graph.openValue (C.templates (tg i)).attach U x)
    (C.roleTable_coefficient (tg i))).trans ((C.selected (tg i)).openValue_all x)

set_option maxHeartbeats 1000000 in

theorem forwardWeight_eq_choiceValue :
    (C.rules N ε).roleContraction (C.forwardMap S M v) C.coefficient
      ⟨C.forwardLabel S M v,C.forward_accepts S M v⟩ = S.choiceValue M C.Index C.termValue v :=
  C.mapWeight_eq_choiceValue S M v (C.forwardMap S M v) rfl
    (C.forward_portNumber S M v) (C.forward_accepts S M v)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchRecord.Partition

open UniformDecorations
variable {V E A J B : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J] {K : ℕ}
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
variable {w : ℕ} (U : Tables B w)

private theorem dart_eq {n : ℕ} {θ : Fin n → MapType} {d t : PatchDart θ}
    (h : d.1 = t.1) (k : d.2.val = t.2.val) : d = t := by
  rcases d with ⟨v,b⟩
  rcases t with ⟨u,c⟩
  obtain rfl : v = u := h
  exact congrArg (Sigma.mk v) (Fin.ext k)

omit [Fintype J] in
private theorem internal_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : (P.record M z name j).toPiece.graph.Port i) :
    let R := (P.record M z name j).shape
    R.read (.inl d.val) = ⟨i,R.slotEquiv i (.inl d)⟩ := by
  let R := (P.record M z name j).shape
  have hi : (R.read (.inl d.val)).1 = i := (R.read_internal_owner _ _).trans d.property
  exact dart_eq hi (R.slotEquiv_internal_val d).symm

omit [Fintype J] in
private theorem stub_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : {t // (P.record M z name j).toPiece.attach t = i}) :
    let R := (P.record M z name j).shape
    d.val.val = ⟨i,R.slotEquiv i (.inr d)⟩ := by
  let R := (P.record M z name j).shape
  exact dart_eq d.property (R.slotEquiv_stub_val d).symm

omit [Fintype J] in

theorem entry_oldTable (a : E → Bits w) (j : J) (i : (P.record M z name j).shape.Vertex) :
    (view M).localize U (P.vertexAt name j i) (M.graph.atVertex a _) =
      (P.record M z name j).shape.oldTable U i
        ((P.record M z name j).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name j e).val) i)
        (fun t => a ((P.cutDarts M z name ⟨j,t.val⟩).1.val)) := by
  let R := (P.record M z name j).shape
  apply congrArg (U (M.typeAt (P.vertexAt name j i)))
  funext k
  obtain ⟨(p | s),rfl⟩ := (R.slotEquiv i).surjective k
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inl p)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inl p)))
    rw [Equiv.symm_apply_apply]
    have hp := congrArg (fun d : E × Bool => a d.1) (wire_darts M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j)) (P.bounded j) p.val.1 p.val.2)
    exact (congrArg f (P.internal_read M z name j i p).symm).trans hp
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inr s)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inr s)))
    rw [Equiv.symm_apply_apply]
    exact congrArg f (P.stub_read M z name j i s).symm

set_option maxHeartbeats 500000 in

theorem eval_eq_sum_records [CommSemiring B] :
    eval M U = ∑ x : M.graph.CrossEdge P.part → Bits w,
      ∏ j, (P.record M z name j).shape.oldValue U
        (fun s => x ((P.cutDarts M z name ⟨j,s⟩).1)) := by
  unfold eval contraction PatchShape.oldValue openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let left (a : E → Bits w) := ∏ v, (view M).localize U v (M.graph.atVertex a v)
  let right (x : (M.graph.CrossEdge P.part → Bits w) ×
        ((i : J) → (P.record M z name i).shape.toPiece.Edge → Bits w)) :=
    ∏ i, ∏ v, (P.record M z name i).shape.oldTable U v
      ((P.record M z name i).toPiece.graph.atVertex (x.2 i) v)
      (fun t => x.1 ((P.cutDarts M z name ⟨i,t.val⟩).1))
  change (∑ a : E → Bits w, left a) = ∑ x, right x
  refine @Fintype.sum_equiv _ _ B ?_ ?_ inferInstance (P.splitState (w := w) M z name) left right ?_
  intro a
  let term (v : vertices (P.record M z name)) :=
    (P.record M z name v.1).shape.oldTable U v.2
      ((P.record M z name v.1).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name v.1 e).val) v.2)
      (fun t => a ((P.cutDarts M z name ⟨v.1,t.val⟩).1.val))
  refine Eq.trans ?_ (Fintype.prod_sigma term)
  refine Fintype.prod_equiv (P.oldVertex M z name).symm _ term ?_
  intro v
  obtain ⟨⟨j,i⟩,rfl⟩ := (P.oldVertex M z name).surjective v
  rw [Equiv.symm_apply_apply]
  exact P.entry_oldTable M z name U a j i

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

variable [∀ R, Fintype (Term R)] (U : Tables B w)
    (localSum : ∀ (R : Checked N K ε) x, R.val.shape.oldValue U x = ∑ t, val R t x)

private theorem univ_congr {X : Type*} (i j : Fintype X) : @Finset.univ X i = @Finset.univ X j :=
  congrArg (fun k => @Finset.univ X k) (Subsingleton.elim i j)

include localSum in

theorem eval_eq_sum_choices :
    eval M.map U = ∑ t : (C.family Term).Label M, C.choiceValue M Term val t := by
  let atStub (x : (C.pairing M).Wire → Bits w) (j : C.Occ M) (s : (C.record M j).shape.Stub) :=
    x (((C.pairing M).ends.symm ⟨j,s⟩).1)
  have factor : eval M.map U = ∑ x : (C.pairing M).Wire → Bits w,
      ∏ j, (C.record M j).shape.oldValue U (atStub x j) := by
    refine ((C.partition M).eval_eq_sum_records M.map (C.label M) (C.name M) U).trans ?_
    apply Finset.sum_congr (univ_congr _ _)
    intro x _
    rfl
  rw [factor]
  unfold choiceValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j t => val (C.checked M j) t (atStub x j)))
  exact Finset.prod_congr rfl (fun j _ => localSum (C.checked M j) _)

include localSum in

theorem Z_eq_sum_choices :
    Z N w U = ∑ q : (C.family Term).Choices, C.choiceValue q.1.out Term val q.2 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [classEval_out]
  exact C.eval_eq_sum_choices m.out Term val U localSum

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical

namespace PortGraph.ShapeCatalogue
open ReplacementTemplate ReplacementChoices UniformDecorations

variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

include S ha hε in

theorem Zpoly_eq_acceptedWeight :
    Zpoly N w = ∑ x : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class,
      (C.rules N ε).acceptedWeight code C.coefficient x := by
  have expanded := S.Z_eq_sum_choices C.Index C.termValue (PatchShape.RecordTerm.worldTable F w)
    (fun r x => C.sum_value r.val.shape r.property.connected x)
  refine expanded.trans ?_
  let e := (S.family C.Index).choicesEquivClass.trans (C.classEquiv S ha hε code)
  refine Fintype.sum_equiv e _ _ ?_
  intro q
  let x : (S.family C.Index).Rep := ⟨q.1.out,q.2⟩
  change _ = (C.rules N ε).acceptedWeight code C.coefficient
    (((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).classOf
      (C.forwardRep S ha hε code x))
  symm
  refine ((C.rules N ε).acceptedRep_weight code C.coefficient (C.forwardMap S x.1 x.2)
    (C.forward_cap S x.1 x.2 ha hε) (C.forward_spherical S x.1 x.2)
    (C.forwardLabel S x.1 x.2) (C.forward_accepts S x.1 x.2)).trans ?_
  exact C.forwardWeight_eq_choiceValue S x.1 x.2

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

noncomputable section

theorem hasNonTreeWireMetric_of_spectralPlane {K : Type*} [Field K]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) : HasNonTreeWireMetric K := by
  let p : Fin 2 × Fin 2 ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x ↦ WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)], by
      intro x y h
      apply Prod.ext <;> apply Fin.ext
      · have hx : (x.1 : ℝ) = (y.1 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        exact_mod_cast hx
      · have hx : (x.2 : ℝ) = (y.2 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
        exact_mod_cast hx⟩
  obtain ⟨φ, hpos, hprice⟩ := P.normalized_group p
  let c := P.price (Raw.diagonal (Fin 2 × Fin 2) K (Fin 2)) p
  have hc : 0 < c := hpos
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have hW : W.coeff ≠ 0 := by
    intro h
    have h0 := congrFun h (fun _ ↦ (0 : Fin 2))
    change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = (0 : K) at h0
    rw [Raw.diagonal_coeff_at (0 : Fin 2)] at h0
    simp at h0
  have hdist (i j : Fin 2 × Fin 2) : c * rawWireDistance φ 1 i j = dist (p i) (p j) := by
    have h := (hprice ![i, j] W hW).symm.trans (P.wire (p ∘ ![i, j]))
    simpa only [rawWireDistance, rawLogPrice, one_mul, c, W, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
  refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance, φ, (0, 0), (1, 1), (0, 1), (1, 0), ?_⟩
  dsimp only
  apply (mul_lt_mul_iff_of_pos_left hc).mp
  rw [mul_max_of_nonneg _ _ hc.le]
  simp only [mul_add, hdist, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hx (i : Fin 2 × Fin 2) : (p i).ofLp 0 = (i.1 : ℝ) := rfl
  have hy (i : Fin 2 × Fin 2) : (p i).ofLp 1 = (i.2 : ℝ) := rfl
  norm_num [hx, hy, Real.dist_eq]
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg 2]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.choicesEquivClass_apply _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial Filter
open scoped Classical

variable {F : Type*} [Field F]

private theorem grid_pin_cost {m k : ℕ} (E : Fin m → Fin k → Prop) (hsize : 0 < m+k) :
    let N := m*k + 2*(m+k)
    let bits := GridPin.pinConstant * Nat.clog 2 (2*N)
    ∃ W : ℕ, 0 < W ∧ W ≤ bits ∧
      polynomialProgramCost (IndependentSetGrid.polynomial (R := F) E) ≤
        2^bits + polynomialProgramCost (Zpoly (F := F) N W) := by
  let N := m*k + 2*(m+k)
  by_cases h : 0 < m ∧ 0 < k
  · obtain ⟨W,pos,width,p,cost,identity⟩ := GridPin.initialPin (K := F) h.1 h.2 E
    refine ⟨W,pos,width,?_⟩
    rw [identity]
    exact (polynomialProgramCost_bind_le p _).trans (Nat.add_le_add_right cost _)
  · have he (i : Fin m) (j : Fin k) : ¬ E i j :=
      (h ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩).elim
    have hN : 0 < N := by dsimp [N]; omega
    have hlog : 0 < Nat.clog 2 (2*N) := Nat.clog_pos (by decide) (by omega)
    have hc : 0 < GridPin.pinConstant := by unfold GridPin.pinConstant; omega
    have hbits : Nat.clog 2 (2*N) ≤ GridPin.pinConstant * Nat.clog 2 (2*N) :=
      Nat.le_mul_of_pos_left _ hc
    refine ⟨1,by decide,hlog.trans_le hbits,?_⟩
    apply (IndependentSetGrid.programCost_edgeless (F := F) he).trans
    calc
      2*(m+k) ≤ 2*N := by dsimp [N]; omega
      _ ≤ 2^(Nat.clog 2 (2*N)) := Nat.le_pow_clog (by decide) _
      _ ≤ 2^(GridPin.pinConstant * Nat.clog 2 (2*N)) := Nat.pow_le_pow_right (by decide) hbits
      _ ≤ _ := Nat.le_add_right _ _

theorem grid_compress_of_rounds
    (rounds : ∀ a : ℕ, 2 ≤ a → ∃ C : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(C*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w'))
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W := by
  intro a ha
  obtain ⟨C,hr⟩ := rounds a ha
  let D := max C (max GridPin.pinConstant (Fintype.card (PortGraph.MapClass 1)+4))
  have hCD : C ≤ D := le_max_left ..
  have hpD : GridPin.pinConstant ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hbaseD : Fintype.card (PortGraph.MapClass 1)+4 ≤ D := (le_max_right ..).trans (le_max_right ..)
  let b := gridTableCompressionOfCircuits (Zpoly (F := F)) a D
    (fun w _ => (Zpoly_one_cost (F := F) w).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hbaseD)))
    (fun n w hn hw => by
      obtain ⟨w',hpos,hsize,p,hcost,hpoly⟩ := hr n w hn hw
      exact ⟨w', hpos, hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
        p, hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)), hpoly⟩)
  refine ⟨b, ?_⟩
  filter_upwards [order,eventually_gt_atTop 0] with n ho hn
  let N := m n*k n + 2*n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨W,hW,hs,hcost⟩ := grid_pin_cost (F := F) (E n) (by omega)
  rw [ho] at hs hcost
  have hl : (Nat.clog 2 (2*N) : ℝ) ≤ max 1 (2 / Real.log 2) * Real.log (2*N) :=
    (clog_two_mul_le hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg
      (by have : (1:ℝ) ≤ N := by exact_mod_cast hN
          linarith)))
  have hbit : ((GridPin.pinConstant * Nat.clog 2 (2*N) : ℕ) : ℝ) ≤
      D*max 1 (2 / Real.log 2)*Real.log (2*N) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpD) hl (by positivity) (by positivity)
  obtain ⟨r,q,o,hq,hqc⟩ := exists_program_of_cost (IndependentSetGrid.polynomial (R := F) (E n))
  refine ⟨W,hW,((Nat.cast_le (α := ℝ)).mpr hs).trans hbit,r,q,o,
    hq.trans (IndependentSetGrid.contraction_eq_polynomial (E n)).symm, ?_⟩
  rw [hqc]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_add, Nat.cast_pow, ← Real.rpow_natCast] at hc
  exact hc.trans (add_le_add_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hbit) _)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open PortGraph PortGraph.ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial
open UniformDecorations Arithmetic Filter
open scoped Classical

variable {F : Type} [Field F]

theorem uniform_rounds_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (a : ℕ) (ha : 2 ≤ a) :
    ∃ D : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w+D*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(D*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  have ha' : 0 < a := by omega
  let ε : ℝ := 1 / (2 * (a : ℝ))
  have hε : 0 < ε := by dsimp [ε] <;> positivity
  obtain ⟨K,hK,sys⟩ := exists_positive_systems ε hε
  have noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) :=
    fun ⟨P⟩ => tree (hasNonTreeWireMetric_of_spectralPlane P)
  obtain ⟨c,cat⟩ := ShapeCatalogue.nonempty_of_noPlane_q683 noPlane hK
  refine ⟨roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K),?_⟩
  intro n w hn hw
  have hn' : 0 < n := by omega
  obtain ⟨C⟩ := cat w
  exact C.circuit hn' hw (C.Zpoly_eq_acceptedWeight (sys n hn') ha' rfl (C.encodeRole n hn' ε))

theorem grid_compress_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W :=
  grid_compress_of_rounds (uniform_rounds_of_tree tree) m k E order

theorem hasNonTreeWireMetric_of_hardSubcubicGrids [Infinite F]
    {δ : ℝ} (hδ : 0 < δ) (hard : HardSubcubicGrids F δ) : HasNonTreeWireMetric F := by
  by_contra tree
  obtain ⟨G,hG⟩ := hard
  let m := fun n => (G n).m
  let k := fun n => (G n).k
  let edge := fun n => (G n).edge
  have order : ∀ᶠ n : ℕ in atTop, m n + k n = n := Eventually.of_forall (fun n => (G n).order)
  exact independentSetGrid_contradiction m k edge order (grid_compress_of_tree tree m k edge order) hδ hG

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

theorem le_of_strict_restricted_spectral_comparison
    {S T : Type*} [CommSemiring S] [CommSemiring T] [Preorder T]
    (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n)
    (x y : S)
    (gap : ∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val (i x) < g.val (i y)) :
    f x ≤ f y := by
  have hne (z : S) : i (z + 1) ≠ 0 := by
    intro hz
    have hle := hmono (z + 1) 0 (by simp [hz])
    simp at hle
  obtain ⟨C, _, hC⟩ := hcompare (i (x + 1)) (i (y + 1)) (hne x) (hne y) (by
    intro g
    simp only [map_add, map_one, g.2.2.2.1]
    exact add_lt_add_left (gap g) _)
  have hle : f (x + 1) ≤ f (y + 1) := by
    apply nnreal_le_of_pow_le_polynomial_mul_pow C
    intro m hm
    have hp := hmono ((x + 1) ^ m) (C • (y + 1) ^ m) (by simpa using hC m hm)
    simp only [map_pow, nsmul_eq_mul, map_mul, map_natCast] at hp
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hnat : C ≤ (m + 1) ^ C :=
      (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hnat
  simpa using hle

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Topology
open Filter

section

theorem exists_separating_pair_of_finite {S J : Type*} [CommSemiring S] [Fintype J]
    (A B : J → S) (f : S →+* ℝ≥0) (G : Set (S →+* ℝ≥0))
    (hf : ∀ j, f (A j) < f (B j))
    (hpos : ∀ g ∈ G, ∀ j, 0 < g (B j))
    (hG : ∀ g ∈ G, ∃ j, g (B j) < g (A j)) :
    ∃ X Y : S, f X < f Y ∧ ∀ g ∈ G, g Y < g X := by
  classical
  let D := ∏ j, B j
  let C (j : J) := A j * ∏ i ∈ Finset.univ.erase j, B i
  have hD (j : J) : D = B j * ∏ i ∈ Finset.univ.erase j, B i :=
    (Finset.mul_prod_erase _ B (Finset.mem_univ j)).symm
  have hB (j : J) : 0 < f (B j) := zero_le.trans_lt (hf j)
  have hd : 0 < f D := by
    simp only [D, map_prod]
    exact Finset.prod_pos fun j _ ↦ hB j
  have hc (j : J) : f (C j) < f D := by
    rw [hD j]
    simp only [C, map_mul, map_prod]
    exact mul_lt_mul_of_pos_right (hf j) (Finset.prod_pos fun i _ ↦ hB i)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ j, (f (C j) / f D) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one hd).mpr (hc j))
  obtain ⟨n, hsum, hn⟩ := ((hlim.eventually_lt_const zero_lt_one).and
    (eventually_gt_atTop 0)).exists
  refine ⟨∑ j, (C j) ^ n, D ^ n, ?_, ?_⟩
  · simp only [map_sum, map_pow]
    apply (div_lt_one (pow_pos hd n)).mp
    simpa only [div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul] using hsum
  · intro g hg
    obtain ⟨j, hj⟩ := hG g hg
    have hj' : g D < g (C j) := by
      rw [hD j]
      simp only [C, map_mul, map_prod]
      exact mul_lt_mul_of_pos_right hj (Finset.prod_pos fun i _ ↦ hpos g hg i)
    simp only [map_sum, map_pow]
    exact (pow_lt_pow_left₀ hj' zero_le hn.ne').trans_le
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ g (C i) ^ n) (Finset.mem_univ j))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal
section

private theorem exists_nat_threshold {x y : ℝ≥0} (h : x < y) :
    ∃ n m : ℕ, x * n < m ∧ (m : ℝ≥0) < y * n := by
  have hxy : (x : ℝ) < (y : ℝ) := h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((y : ℝ) - x))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hn
  let m := ⌊(x : ℝ) * n⌋₊ + 1
  have hl : (x : ℝ) * n < m := by
    simpa [m] using Nat.lt_floor_add_one ((x : ℝ) * n)
  have hr : (m : ℝ) < (y : ℝ) * n := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ (x : ℝ) * n by positivity), hgap]
  exact ⟨n, m, by exact_mod_cast hl, by exact_mod_cast hr⟩

private theorem opposing_of_lt {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    {x : S} (h : f x < g x) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨n, m, hf, hg⟩ := exists_nat_threshold h
  refine ⟨x * n + 1, (m : S) + 1, ?_, ?_, ?_⟩
  · simpa using hf
  · simpa using hg
  · intro e
    simp only [map_add, map_mul, map_natCast, map_one]
    exact ⟨by positivity, by positivity⟩

theorem exists_opposing_evaluations {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    (hne : f ≠ g) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! hall
    exact hne (RingHom.ext hall)
  rcases lt_or_gt_of_ne hx with hf | hg
  · exact opposing_of_lt f g hf
  · obtain ⟨B, C, h₁, h₂, hp⟩ := opposing_of_lt g f hg
    exact ⟨C, B, h₂, h₁, fun e => (hp e).symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [CommSemiring K]

theorem restricts_diagonal_mul_of_coefficients {α : Type v} [Fintype α] {X Y : Raw.{v} I K}
    (h : ∃ M : ∀ (_ : α) i, X.Leg i → Y.Leg i → K, ∀ x,
      X.coeff x = ∑ a, ∑ y, Y.coeff y * ∏ i, M a i (x i) (y i)) :
    X.Restricts ((diagonal I K α).mul Y) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i x y => M y.1 i x y.2, fun x => ?_⟩
  rw [hM x]
  symm
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => α) Y.Leg
  calc
    _ = ∑ p : (I → α) × (∀ i, Y.Leg i),
        (diagonal I K α).coeff p.1 * Y.coeff p.2 * ∏ i, M (p.1 i) i (x i) (p.2 i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, y]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
      exact Finset.sum_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
open scoped Classical
variable {I K L : Type*} [Fintype I] [Field K] [Field L] [Algebra K L]

private theorem retract_prod {D : Type*} [Fintype D] (b : Module.Basis D K L)
    (P : L →ₗ[K] K) (m : I → L) :
    P (∏ i, m i) = ∑ j : I → D, P (∏ i, b (j i)) * ∏ i, b.repr (m i) (j i) := by
  classical
  have hm (i : I) : m i = ∑ j, algebraMap K L (b.repr (m i) j) * b j := by
    simpa only [Algebra.smul_def] using (b.sum_repr (m i)).symm
  conv_lhs => arg 2; arg 2; ext i; rw [hm i]
  rw [Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem retract_mul (P : L →ₗ[K] K) (a : K) (b : L) :
    P (algebraMap K L a * b) = a * P b := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem descend_coefficients [Nonempty I] [FiniteDimensional K L]
    {X Y : Raw.{v} I K}
    (h : (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L))) :
    let D := Fin (Module.finrank K L)
    ∃ M : ∀ (_ : I → D) i, X.Leg i → Y.Leg i → K, ∀ x, X.coeff x =
      ∑ j : I → D, ∑ y, Y.coeff y * ∏ i, M j i (x i) (y i) := by
  classical
  let D := Fin (Module.finrank K L)
  let b := Module.finBasis K L
  obtain ⟨P, hP⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K L))
  obtain ⟨N, hN⟩ := h
  let t := Classical.arbitrary I
  let M (j : I → D) (i : I) (x : X.Leg i) (y : Y.Leg i) :=
    (if t = i then P (∏ k, b (j k)) else 1) * b.repr (N i x y) (j i)
  refine ⟨M, fun x => ?_⟩
  have hx := LinearMap.congr_fun hP (X.coeff x)
  change P (algebraMap K L (X.coeff x)) = X.coeff x at hx
  have heq := hN x
  change algebraMap K L (X.coeff x) =
    ∑ y, algebraMap K L (Y.coeff y) * ∏ i, N i (x i) (y i) at heq
  rw [← hx, heq, map_sum]
  have hterm (y : ∀ i, Y.Leg i) := retract_prod b P (fun i => N i (x i) (y i))
  simp_rw [retract_mul, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  simp only [M, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

theorem le_nat_mul_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    X ≤ ((Module.finrank K L ^ Fintype.card I : ℕ) : TensorClass.{v} I K) * Y := by
  classical
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  change (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L)) at h
  obtain ⟨M, hM⟩ := descend_coefficients h
  let W := I → Fin (Module.finrank K L)
  let A := ULift.{v} (Fin (Fintype.card W))
  let e : A ≃ W := Equiv.ulift.trans (Fintype.equivFin W).symm
  have hc : X.Restricts ((Raw.diagonal I K A).mul Y) := by
    apply Raw.restricts_diagonal_mul_of_coefficients
    refine ⟨fun a => M (e a), fun x => ?_⟩
    rw [hM]
    exact (e.sum_comp _).symm
  change ofRaw X ≤ _ * ofRaw Y
  simpa only [ofRaw_mul, ofRaw_diagonal_eq_natCast, A, W, Fintype.card_ulift,
    Fintype.card_fin, Fintype.card_fun] using ofRaw_le_iff.mpr hc

theorem spectral_le_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  let ψ := normalizedSpectrum.toRingHom φ
  let C := Module.finrank K L ^ Fintype.card I
  have hpow (n : ℕ) : mapScalars (algebraMap K L) (X ^ n) ≤ mapScalars (algebraMap K L) (Y ^ n) := by
    simp only [map_pow]
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ] using mul_mono ih h
  apply nnreal_le_of_pow_le_polynomial_mul_pow C
  intro n hn
  have hh : ψ (X ^ n) ≤ ψ ((C : TensorClass.{v} I K) * Y ^ n) :=
    φ.property.2.2.2.2 _ _ (le_nat_mul_of_finite_baseChange (hpow n))
  rw [map_mul, map_pow, map_pow, map_natCast] at hh
  have hC : C ≤ (n + 1) ^ C :=
    C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I F L : Type*} [Fintype I] [Field F] [Field L] [Algebra F L]

theorem exists_finite_restriction_of_mapScalars {X Y : Raw.{v} I F}
    (h : (X.mapScalars (algebraMap F L)).Restricts (Y.mapScalars (algebraMap F L))) :
    ∃ S : IntermediateField F (AlgebraicClosure F), FiniteDimensional F S ∧
      (X.mapScalars (algebraMap F S)).Restricts (Y.mapScalars (algebraMap F S)) := by
  classical
  obtain ⟨M, hM⟩ := h
  let V := Σ i, X.Leg i × Y.Leg i
  let a : V → L := fun ⟨i, x, y⟩ => M i x y
  obtain ⟨b, hb⟩ := exists_specialization (F := F) (AlgebraicClosure F) a
  let S := IntermediateField.adjoin F (Set.range b)
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral), ?_⟩
  let B (v : V) : S := ⟨b v, IntermediateField.subset_adjoin F _ ⟨v, rfl⟩⟩
  refine ⟨fun i x y => B ⟨i, x, y⟩, fun x => ?_⟩
  let p : MvPolynomial V F := MvPolynomial.C (X.coeff x) -
    ∑ y, MvPolynomial.C (Y.coeff y) * ∏ i, MvPolynomial.X ⟨i, x i, y i⟩
  have hp : MvPolynomial.aeval a p = 0 := by
    simp [p, a, sub_eq_zero]
    exact hM x
  apply Subtype.ext
  have hx := hb p hp
  simp [p, sub_eq_zero] at hx
  simp [B, Raw.mapScalars]
  exact hx

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [Nonempty I] [Field K] [Field L] [Algebra K L]

theorem spectral_le_of_baseChange
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  obtain ⟨S, hS, hxy⟩ := Raw.exists_finite_restriction_of_mapScalars (X := X) (Y := Y) h
  exact spectral_le_of_finite_baseChange (L := S) φ hxy

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal
open Set

section

private theorem exists_finite_opposition {S E : Type*} [Semiring S]
    [TopologicalSpace E] [CompactSpace E] (f : S →+* ℝ≥0) (g : E → S →+* ℝ≥0)
    (hcont : ∀ s, Continuous (fun e ↦ g e s))
    (hne : ∀ e, f ≠ g e) :
    ∃ (J : Finset E) (A B : J → S), (∀ j, f (A j) < f (B j)) ∧
      (∀ e j, 0 < g e (B j)) ∧ ∀ e, ∃ j, g e (B j) < g e (A j) := by
  classical
  choose a b hf hg hpos using fun e ↦ exists_opposing_evaluations f (g e) (hne e)
  let U (e : E) := {q : E | g q (b e) < g q (a e)}
  have hopen (e : E) : IsOpen (U e) := isOpen_lt (hcont _) (hcont _)
  have hcover : (univ : Set E) ⊆ ⋃ e, U e :=
    fun e _ ↦ mem_iUnion.mpr ⟨e, hg e⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨J, fun j ↦ a j.val, fun j ↦ b j.val, fun j ↦ hf j.val,
    fun e j ↦ (hpos j.val (g e)).2, ?_⟩
  intro e
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ (mem_univ e))
  obtain ⟨hj, he⟩ := mem_iUnion.mp hj
  exact ⟨⟨j, hj⟩, he⟩

theorem exists_spectrum_extension {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Preorder T] (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompact : IsCompact (normalizedSpectrum ((· ≤ ·) : T → T → Prop)))
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n) :
    ∃ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), ∀ x, g.val (i x) = f x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : T → T → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp hcompact
  let g (e : E) := (normalizedSpectrum.toRingHom e).comp i
  by_contra hnone
  have hne (e : E) : f ≠ g e := fun he ↦
    hnone ⟨e, fun x ↦ (DFunLike.congr_fun he x).symm⟩
  have hcont (x : S) : Continuous (fun e ↦ g e x) :=
    (continuous_apply (i x)).comp continuous_subtype_val
  obtain ⟨J, A, B, hf, hpos, hcover⟩ := exists_finite_opposition f g hcont hne
  obtain ⟨X, Y, hXY, hYX⟩ := exists_separating_pair_of_finite A B f (range g) hf
    (by rintro _ ⟨e, rfl⟩; exact hpos e) (by rintro _ ⟨e, rfl⟩; exact hcover e)
  exact hXY.not_ge (le_of_strict_restricted_spectral_comparison i f hmono hcompare Y X
    (fun e ↦ hYX (g e) ⟨e, rfl⟩))

namespace SiteTensor

universe v
variable {I F K : Type*} [Fintype I] [Nonempty I] [Field F] [Field K] [Algebra F K]

theorem exists_spectrum_mapScalars
    (f : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·)) :
    ∃ g : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·),
      ∀ x, g.val (mapScalars (algebraMap F K) x) = f.val x :=
  exists_spectrum_extension (mapScalars (algebraMap F K)) (normalizedSpectrum.toRingHom f)
    (fun _ _ h ↦ spectral_le_of_baseChange f h) isCompact_spectrum (strictSpectralComparison I K)

end SiteTensor
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

noncomputable section
open scoped Classical

variable {I : Type} {K : Type*} [Field K]

theorem Raw.mapScalars_group_diagonal {L : Type*} [Field L] (f : K →+* L)
    {H : Type} [Fintype H] (σ : H → I) (D : Type) [Fintype D] :
    ((Raw.diagonal H K D).group σ).mapScalars f = (Raw.diagonal H L D).group σ := by
  unfold Raw.group Raw.diagonal Raw.mapScalars
  congr 1
  funext x
  dsimp only
  simp only [map_sum, apply_ite f, map_one, map_zero]
  apply Finset.sum_congr rfl
  intro d _
  split <;> rfl

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem rawWireDistance_pullbackSpectrum {J : Type} [Fintype J] [Nonempty J]
    (ψ : normalizedSpectrum (S := TensorClass.{0} J L) (· ≤ ·)) (c : ℝ) (s t : J) :
    rawWireDistance (pullbackSpectrum (algebraMap K L) ψ) c s t = rawWireDistance ψ c s t := by
  simp only [rawWireDistance, rawLogPrice, pullbackSpectrum_apply, mapScalars_ofRaw,
    Raw.mapScalars_group_diagonal]

theorem hasNonTreeWireMetric_baseChange (K L : Type*) [Field K] [Field L] [Algebra K L] :
    HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  constructor
  · rintro ⟨J, _, _, φ, a, b, z, w, h⟩
    obtain ⟨ψ, hψ⟩ := exists_spectrum_mapScalars (K := L) φ
    have heq : pullbackSpectrum (algebraMap K L) ψ = φ := Subtype.ext (funext hψ)
    refine ⟨J, inferInstance, inferInstance, ψ, a, b, z, w, ?_⟩
    simpa only [← heq, rawWireDistance_pullbackSpectrum] using h
  · rintro ⟨J, _, _, ψ, a, b, z, w, h⟩
    refine ⟨J, inferInstance, inferInstance, pullbackSpectrum (algebraMap K L) ψ, a, b, z, w, ?_⟩
    simpa only [rawWireDistance_pullbackSpectrum] using h

theorem hasNonTreeWireMetric_iff_of_ringChar_eq {K L : Type*} [Field K] [Field L]
    (hchar : ringChar K = ringChar L) : HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  by_cases hzero : ringChar K = 0
  · let : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hzero
    let : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp (hchar.symm.trans hzero)
    exact (hasNonTreeWireMetric_baseChange ℚ K).symm.trans (hasNonTreeWireMetric_baseChange ℚ L)
  · let : Fact (ringChar K).Prime :=
      ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hzero⟩
    let : CharP L (ringChar K) := ringChar.eq_iff.mp hchar.symm
    let : Algebra (ZMod (ringChar K)) K := ZMod.algebra _ _
    let : Algebra (ZMod (ringChar K)) L := ZMod.algebra _ _
    exact (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) K).symm.trans
      (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) L)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

theorem exists_algebraicallyClosed_reference {p : ℕ} (hp : p.Prime ∨ p = 0) :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K p := by
  rcases hp with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, inferInstance⟩
  · exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial OAI.Computability.BorderVNP.Homogenize

variable {F σ : Type*} [Field F]

private theorem companion_program_wires {r : ℕ} (p : Program F σ r) :
    ∃ q : OAI.Computability.VPVNP.Program F σ p.cost, ∀ i, HasWire q (registerPolynomial p i) := by
  induction p with
  | nil => exact ⟨.nil, fun i => i.elim0⟩
  | @step r p gate ih =>
    obtain ⟨q, wires⟩ := ih
    cases gate with
    | constant a => exact ⟨q, Fin.cases (hasWire_const q a) wires⟩
    | input x => exact ⟨q, Fin.cases (hasWire_var q x) wires⟩
    | add a b =>
      obtain ⟨q', old, new⟩ := append_binary q .add (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | sub a b =>
      obtain ⟨q', old, new⟩ := append_binary q .sub (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | mul a b =>
      obtain ⟨q', old, new⟩ := append_binary q .mul (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩

private theorem circuitCoefficientVectors_subset_companion (d s : ℕ) :
    circuitCoefficientVectors F σ d s ⊆ OAI.Computability.BorderVNP.circuitImage F σ d s := by
  rintro _ ⟨r, p, o, bound, rfl⟩
  obtain ⟨q, available⟩ := companion_program_wires p
  obtain ⟨wire, hwire⟩ := available o
  exact ⟨p.cost, bound, ⟨q,wire⟩, congrArg (OAI.Computability.BorderVNP.coeffVector d) hwire⟩

theorem companion_borderSize_le_degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.borderSize d f ≤ degreeBorderSize d f := by
  apply OAI.Computability.BorderVNP.borderSize_le_iff.mpr
  exact OAI.Computability.BorderVNP.imageClosure_mono (circuitCoefficientVectors_subset_companion d _)
    ((degreeBorderSize_le_iff d _ f).mp le_rfl)

theorem companion_groundBorderSize_le_degreeBorderSize [Infinite F] (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.groundBorderSize d f ≤ degreeBorderSize d f := by
  rw [← OAI.Computability.BorderVNP.borderSize_eq_groundBorderSize]
  exact companion_borderSize_le_degreeBorderSize d f

theorem degreeBorderSizeAtLeast_of_companion_ground [Infinite F]
    (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d f : ℝ)) :
    DegreeBorderSizeAtLeast d b f :=
  lower.trans (Nat.cast_le.mpr (companion_groundBorderSize_le_degreeBorderSize d f))

theorem degreeBorderSizeAtLeast_intCast_of_companion {K : Type*} [Field K]
    (p d : ℕ) [CharP K p] [CharP F p] (b : ℝ) (f : MvPolynomial σ ℤ)
    (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d (map (Int.castRingHom (AlgebraicClosure K)) f) : ℝ)) :
    DegreeBorderSizeAtLeast d b (map (Int.castRingHom F) f) := by
  have atClosure := degreeBorderSizeAtLeast_of_companion_ground d b _ lower
  unfold DegreeBorderSizeAtLeast at atClosure ⊢
  rw [degreeBorderSize_eq_of_charP F (AlgebraicClosure K) p d f]
  exact atClosure

end SpectralBooks
end LinearAlgebra
end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter HyperbolicObstruction

theorem hasNonTreeWireMetric_of_profile_grid_stretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids K δ) :
    HasNonTreeWireMetric K := by
  by_contra tree
  obtain ⟨δ, pos, hard⟩ := stretch (hasProfileShortening_of_tree_q683 tree)
  exact tree (hasNonTreeWireMetric_of_hardSubcubicGrids pos hard)

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open Crossing
noncomputable section
variable {D m A b : ℕ} {K : Type*} [Field K] {budget : ℝ}

private theorem placed {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    (net (m:=m) w).PlacedAt OAI.Computability.BorderVNP.Crossing.antipodalPosition := by
  rintro ⟨i,b⟩
  cases b <;> simp [net, axisPoint, OAI.Computability.BorderVNP.Crossing.antipodalPosition, EuclideanSpace.single, PiLp.single_neg]

private theorem net_value {n : ℕ} (w : Fin n → Wire (AxisSite D)) (T : LocalTables (B:=AxisLeg m) w K)
    (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    (net w).value (tables w T) x = network w T (external x) := by
  classical
  unfold OAI.Computability.BorderVNP.Crossing.Network.value network
  let E : (net (m:=m) w).Assignment ≃ ((e : Fin n) → BitString (w e).width) := Equiv.refl _
  refine Fintype.sum_equiv E _ _ fun s => ?_
  let sites : (net (m:=m) w).Site ≃ AxisSite D := Equiv.refl _
  refine Fintype.prod_equiv sites _ _ fun v => ?_
  change AxisSite D at v
  cases v <;> rfl

private theorem tensor_eq (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    OAI.Computability.BorderVNP.Crossing.antipodalTensor K D m x = crossingTensor K D m (external x) := by
  simp only [OAI.Computability.BorderVNP.Crossing.antipodalTensor, crossingTensor, crossingEntry_eq_indicator, funext_iff, external]

private theorem cost_eq {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    (net (m:=m) w).cost = ∑ e, wireCost (fun s t => dist (axisPoint s) (axisPoint t)) (w e) := by
  unfold OAI.Computability.BorderVNP.Crossing.Network.cost
  let edges : (net (m:=m) w).Edge ≃ Fin n := Equiv.refl _
  refine Fintype.sum_equiv edges _ _ fun i => ?_
  simp [net, edges, wireCost]
  rfl

private theorem oneHot (S : CrossingNetworkSum K D m A budget) (a : Fin A) :
    profileWireCost S.count S.wires (fun i => if i = a then 1 else 0) 1 b =
      (net (m:=m) (S.wires a)).cost + 2*D*b := by
  have unitDist (v : Fin D × Bool) : dist (axisPoint none) (axisPoint (some v)) = 1 := by
    rcases v with ⟨i,t⟩
    cases t <;> simp [axisPoint]
  rw [cost_eq, profileWireCost]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp [wireCost]
    · intro i _ h
      simp [h]
    · simp
  · simp only [Nat.one_mul, unitDist, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem paidIdentity_of_profile (hD : 2 ≤ D) (h : HasProfileShortening K D) :
    ∃ m > 0, Nonempty (OAI.Computability.BorderVNP.Crossing.PaidIdentity K D m) := by
  classical
  obtain ⟨m,A,b,B,ν,S,code,hm,_hA,hν,_hν',save⟩ := h
  have logWidth : Nat.clog 2 A ≤ b := by
    apply Nat.clog_le_of_le_pow
    simpa [BitString] using Fintype.card_le_of_injective _ code.injective
  let cap : ℝ := (1-ν)*2*D*m - 2*D*b
  refine ⟨m,hm,⟨{
    count := A
    net := fun a => net (m:=m) (S.wires a)
    table := fun a => tables (S.wires a) (S.tables a)
    placed := fun a => placed (S.wires a)
    identity := ?_
    cap := cap
    cost_le := ?_
    strict := ?_ }⟩⟩
  · intro x
    rw [tensor_eq, S.realizes]
    exact Finset.sum_congr rfl fun a _ => (net_value (S.wires a) (S.tables a) x).symm
  · intro a
    have step := (save 1 (fun i => if i = a then 1 else 0) (by simp)).1
    rw [oneHot, Nat.cast_one, mul_one] at step
    dsimp [cap]
    linarith
  · have scale : 0 < 2*(D : ℝ)*m := by
      have : 0 < D := by omega
      positivity
    have round : 2*(D:ℝ)*(Nat.clog 2 A : ℝ) ≤ 2*D*b := by gcongr
    dsimp [cap]
    nlinarith [mul_pos hν scale]

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open OAI.Computability.BorderVNP.Crossing
noncomputable section
variable {K L : Type*} [Field K] [Field L] {D m : ℕ}

theorem companionProfile_map (φ : K →+* L) (hD : 2 ≤ D) (h : Crossing.HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening L := by
  obtain ⟨m,hm,⟨e⟩⟩ := paidIdentity_of_profile hD h
  exact ⟨D,hD,m,hm,(mapPaid φ e).profileShortening (by omega) hm⟩

theorem companionProfile_algebraicClosure (hD : 2 ≤ D) (h : Crossing.HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening (AlgebraicClosure K) :=
  companionProfile_map (algebraMap K (AlgebraicClosure K)) hD h

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical BigOperators

theorem hamiltonianCyclePolynomial_eq_spanning (R : Type*) [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    hamiltonianCyclePolynomial R m =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ),
        ∏ i : Fin m, MvPolynomial.X (i,p i) := by
  exact (Finset.sum_subtype (p:=fun p : Equiv.Perm (Fin m) => p.IsCycleOn Set.univ)
    (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ))
    (fun _ => by simp [hm])
    (fun p : Equiv.Perm (Fin m) => ∏ i : Fin m, MvPolynomial.X (R:=R) (i,p i))).symm

theorem gridProjections_of_hamiltonian {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) (j : ℕ → ℕ) (hj : ∀ n, 2 ≤ j n)
    {A b : ℕ} (size : ∀ᶠ n : ℕ in atTop, j n ^ 3 + j n + 25 * (j n ^ 6 + j n ^ 3) ≤ A*n^b)
    (projection : ∀ n, ∃ p : (Fin (j n) × Fin (j n)) → ProjectionAtom F (σ n),
      project p (hamiltonianCyclePolynomial F (j n)) = f n) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, C*n^d ≤ N → Nonempty (GridProjection F (σ n) (f n) N) := by
  refine ⟨A+1,b+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  filter_upwards [size,eventually_ge_atTop 1] with n hn hpos
  intro N hN
  have hbound : A*n^b ≤ (A+1)*n^(b+1) :=
    Nat.mul_le_mul (Nat.le_succ A) (Nat.pow_le_pow_right hpos (Nat.le_succ b))
  obtain ⟨grid⟩ := exists_gridProjection_of_hamiltonian F (hj n) (hn.trans (hbound.trans hN))
  obtain ⟨p,hp⟩ := projection n
  rw [← hp]
  exact ⟨grid.project p⟩

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical
universe u

theorem companionPstar_gridProjections (F : Type u) [Field F] :
    ∃ A b : ℕ, 0 < A ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection F (Fin n × Bool)
        (MvPolynomial.map (Int.castRingHom F) (OAI.Computability.BorderVNP.Pstar n)) N) := by
  obtain ⟨j,_,poly,_,order,projected,_⟩ := OAI.Computability.BorderVNP.uniform_matrix_projections_with_order.{u}
  have bound := ((poly.pow 3).add poly).add
    ((OAI.Computability.VPVNP.PolynomiallyBounded.const 25).mul ((poly.pow 6).add (poly.pow 3)))
  obtain ⟨A,b,start,hbound⟩ := bound
  apply gridProjections_of_hamiltonian _ j (fun n => (order n).1) (A:=A) (b:=b)
  · exact eventually_atTop.mpr ⟨start,hbound⟩
  · intro n
    obtain ⟨p,hp⟩ := projected n F
    refine ⟨p,?_⟩
    rw [hamiltonianCyclePolynomial_eq_spanning F (m:=j n) (by have := (order n).1; omega)]
    exact hp

theorem hardSubcubicGrids_of_companionPstar {F : Type*} [Field F] {ε : ℝ} (hε : 0 < ε)
    (hard : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε))
      (MvPolynomial.map (Int.castRingHom F) (OAI.Computability.BorderVNP.Pstar n))) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ := by
  obtain ⟨A,b,hA,hb,projected⟩ := companionPstar_gridProjections F
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have pos : 0 < ε / b := div_pos hε hb'
  refine ⟨(ε/b)/2,by positivity,?_⟩
  exact hardSubcubicGrids_of_polynomial_projections _ hA hb projected hε (by positivity) (by linarith) hard

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter
open scoped BigOperators
universe u

theorem companion_signed_border_stretch (K : Type) [Field K] (p : ℕ) [CharP K p]
    {D : ℕ} (hD : 2 ≤ D) (short : Crossing.HasProfileShortening K D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (F : Type u) [Field F] [CharP F p], ∀ᶠ n : ℕ in atTop,
      let f := MvPolynomial.map (Int.castRingHom F) (OAI.Computability.BorderVNP.Pstar n)
      (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (OAI.Computability.BorderVNP.borderSize n f : ℝ) ∧
        DegreeBorderSizeAtLeast n ((2 : ℝ) ^ ((n : ℝ) ^ ε)) f := by
  obtain ⟨ε, pos, hard⟩ := OAI.Computability.BorderVNP.ProvedStretch.profile_q683 K p
    (CompanionBridge.companionProfile_algebraicClosure hD short)
  refine ⟨ε, pos, ?_⟩
  intro F _ _
  filter_upwards [hard] with n hn
  dsimp only
  refine ⟨?_, degreeBorderSizeAtLeast_intCast_of_companion p n _ _ hn⟩
  rw [OAI.Computability.BorderVNP.borderSize_intCast_eq (K := F) (F := AlgebraicClosure K) p,
    OAI.Computability.BorderVNP.borderSize_eq_groundBorderSize]
  exact hn

private theorem allFieldBounds (F : Type*) [Field F] :
    HasNonTreeWireMetric F ∧ RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  obtain ⟨K, _, closed, hp⟩ := exists_algebraicallyClosed_reference
    (CharP.char_is_prime_or_zero F (ringChar F))
  let : IsAlgClosed K := closed
  let : CharP K (ringChar F) := hp
  have witness : HasNonTreeWireMetric K := by
    apply hasNonTreeWireMetric_of_profile_grid_stretch
    intro shortening
    obtain ⟨ε, pos, hard⟩ := companion_signed_border_stretch.{0} K (ringChar F) (D := 2) le_rfl shortening
    exact IndependentSetGraph.hardSubcubicGrids_of_companionPstar pos ((hard K).mono fun _ hn => hn.2)
  have heq : ringChar K = ringChar F := ringChar.eq_iff.mpr hp
  exact ⟨(hasNonTreeWireMetric_iff_of_ringChar_eq heq).mp witness,
    rank_and_exponent_of_nonTreeWireMetric_q683 witness F heq⟩

theorem nonTreeWireMetric_every_field (F : Type*) [Field F] : HasNonTreeWireMetric F :=
  (allFieldBounds F).1

theorem matrix_spectral_plane_oai (F : Type*) [Field F] :
    ∃ P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T) :=
  exists_jointly_convex_spectral_plane_q683 (nonTreeWireMetric_every_field F)

end SpectralBooks
end LinearAlgebra
end OAI
end

theorem solution.{u_1} : type_of% @OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane_oai.{u_1} := @OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane_oai.{u_1}
