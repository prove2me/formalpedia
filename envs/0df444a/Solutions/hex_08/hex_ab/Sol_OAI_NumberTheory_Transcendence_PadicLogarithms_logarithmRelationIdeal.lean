-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:31:44.758703+00:00
-- url     : https://prove2.me/submissions/7296f72b-1928-4f93-95c7-817d6acb2c78

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_d8.hex_57.Def_PadicLogarithms
import Definitions.hex_01.hex_76.Def_OAIQ840LP001
import Definitions.hex_99.hex_bb.Def_OAIQ840LP002
import Theorems.hex_99.hex_da.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_algebraicIndependent_logarithms

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The local logarithm via a limit of powers

On the open unit disc around 1 the logarithm series equals the limit
of (x^(p^n) - 1) / p^n as n tends to infinity. We prove this directly
by the binomial formula and dominated convergence. This also makes
the homomorphism property transparent.
-/

noncomputable section
namespace PadicComplex

open Topology Filter

namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p

lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

end LogTheory
end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Approximation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approaching one by balanced powers

Any nonzero Cp element has a positive power that, rebalanced by a
power of p, lies as close as desired to one. By density and the
ultra inequality, it suffices to treat elements of finite extensions,
where the claim follows from compactness of the shell of norms from
one to p.
-/

namespace PadicComplex
namespace LogTheory

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]

section Compact
variable [NormedAlgebra ℚ_[p] K]

private lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩

lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact

lemma close_pow [IsUltrametricDist K] {r : ℝ} (hr : r ≤ 1)
    {x : K} (hx : ‖x-1‖ < r) (n : ℕ) : ‖x^n-1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact close_mul hr ih hx

open IntermediateField in
lemma approximation_of_algebraic [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    Approximation p K := by
  intro r hr x hx
  let L := ℚ_[p]⟮x⟯
  let y : L := AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  have hy : y ≠ 0 := fun h => hx (congrArg L.val h)
  obtain ⟨n, hn, z, hz⟩ := approximation_of_proper p r hr y hy
  refine ⟨n, hn, z, ?_⟩
  change ‖L.val _‖ < r at hz
  rw [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hz
  exact hz

lemma approximation_cp : Approximation p ℂ_[p] := by
  intro r hr x hx
  let ε := min r 1
  have hpos : 0 < ε := lt_min hr zero_lt_one
  have hle : ε ≤ 1 := min_le_right _ _
  have hx' := norm_pos_iff.mpr hx
  let f := algebraMap (PadicAlgCl p) ℂ_[p]
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (mul_pos hpos hx')
  have h1 : ‖f y / x - 1‖ < ε := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ hx', ← dist_eq_norm, dist_comm]
  have hfy : f y ≠ 0 := (div_ne_zero_iff.mp (close_ne (h1.trans_le hle))).1
  obtain ⟨n, hn, z, hz⟩ := approximation_of_algebraic p ε hpos y
    (fun h => hfy (by rw [h, map_zero]))
  have h2 : ‖f y ^ n * (p : ℂ_[p]) ^ z - 1‖ < ε := by
    have : ‖f (y ^ n * (p : PadicAlgCl p) ^ z - 1)‖ < ε := by
      change ‖((_ : PadicAlgCl p) : ℂ_[p])‖ < ε
      rwa [norm_extends]
    rwa [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at this
  have h := close_mul hle (close_pow hle (close_inv hle h1) n) h2
  rw [inv_div, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hfy] at h
  exact ⟨n, hn, z, h.trans_le (min_le_left ..)⟩

end LogTheory

end PadicComplex
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace IsLog

variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf

lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)

lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]

lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow] <;> ring

variable [hp : Fact p.Prime] [CharZero K]

lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]

end IsLog

variable {p : ℕ} [Fact p.Prime]

lemma log_one : log (1 : ℂ_[p]) = 0 := (isLog p).one

lemma log_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy

lemma log_zpow (x : ℂ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z

end PadicComplex

open PadicComplex PadicComplex.LogTheory
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Exp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential and logarithm

We verify the exponential series' exact convergence disc
(Cp, and normed extensions of Qp), and prove norm estimates
and the inverse relationship between exponential and logarithm.
-/

noncomputable section

namespace PadicComplex

open Filter NormedSpace Topology

variable (p : ℕ) [hp : Fact p.Prime]

include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _

lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))

lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]

namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]

private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]

lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))

variable {p K}

variable [CompleteSpace K]

variable [IsUltrametricDist K]

section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))

omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr

private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end

section
omit [CompleteSpace K]
variable {f : K → K}

lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)

end

variable {f : K → K}

section
omit [CompleteSpace K]

lemma kernel [CharZero K] (hf : IsLog p f) (ha : Approximation p K)
    {x : K} (hx : x ≠ 0) :
    f x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : K)^z := by
  constructor
  · intro h
    obtain ⟨m, hm, z, hz⟩ := ha _ (expRadius_pos p) x hx
    refine ⟨m, hm, -z, ?_⟩
    have := (norm_log hf hz).symm
    rw [hf.balanced hx, h, mul_zero, norm_zero, norm_eq_zero, sub_eq_zero] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  · rintro ⟨m, hm, z, h⟩
    apply_fun f at h
    rw [hf.pow, hf.zpow, hf.at_p, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end

end LogTheory

variable {p}

lemma log_eq_zero {x : ℂ_[p]} (hx : x ≠ 0) :
    log x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : ℂ_[p])^z :=
  LogTheory.kernel (isLog p) (LogTheory.approximation_cp p) hx

end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Consequences_Reduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of independence to the local setting

Given linearly independent logarithms, change scale by positive
integers so the local quantitative estimate applies (also the
starting point for our measure bound). In particular this gives
nonvanishing; return to the original scale. This proves the first
assertion of `thm:main`.
-/

noncomputable section
namespace PadicComplex

lemma log_prod {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {x : ι → ℂ_[p]} (hne : ∀ i ∈ s, x i ≠ 0) :
    log (∏ i ∈ s, x i) = ∑ i ∈ s, log (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_one]
  | @insert i s hi IH =>
    rw [Finset.forall_mem_insert] at hne
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul hne.1
      (Finset.prod_ne_zero_iff.mpr hne.2), IH hne.2]

end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Consequences_Relations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two consequences of universal specialization

* The ideal of relations in `thm:main`: specialize from the additive
  subgroup generated by the logarithms, to the quotient of the
  polynomial ring by the proposed ideal.
* Four exponentials. We'd have four logarithms a,b,c,d with ad = bc
  but each of (a,b) and (a,c) rationally independent. Specializing
  to the rationals, setting a but neither b nor c to zero, rules
  this out.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial
variable {p : ℕ} [Fact p.Prime]

private lemma comb_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] (x : ι → A)
    (i : ι) : comb x (Pi.single i 1) = x i := by
  simp [comb, Pi.single_apply]

private lemma relations (hs : Specialization) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} [Fintype ι] (L : ι → ℂ_[p]) (hL : ∀ i, L i ∈ logs p) :
    RingHom.ker (aeval (R := k) L) =
      Ideal.span {A | ∃ n : ι → ℤ, A = comb X n ∧ comb L n = 0} := by
  classical
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  case refine_2 =>
    rintro _ ⟨n, rfl, hn⟩
    have : aeval (R := k) L (comb X n) = comb L n := by simp [comb]
    exact RingHom.mem_ker.mpr (this.trans hn)
  let I : Ideal (MvPolynomial ι k) := Ideal.span {A | ∃ n : ι → ℤ, A = comb X n ∧ comb L n = 0}
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨φ, hφ⟩ := hs p k hk (comb L) (q.toLinearMap.toAddMonoidHom.comp (comb X))
    (fun n hn => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl, hn⟩))
  let y (i : ι) : logRing p k := ⟨L i, Algebra.subset_adjoin (hL i)⟩
  have hfac : q = φ.comp (aeval y) := by
    refine algHom_ext fun i => ?_
    have := hφ (Pi.single i 1) (by rw [comb_single]; exact hL i)
    change φ _ = q (comb X _) at this
    simp only [comb_single] at this
    rw [AlgHom.comp_apply, aeval_X]
    exact this.symm
  have he : aeval (R := k) L = (logRing p k).val.comp (aeval y) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  rw [he]
  intro A hA
  have hzero : aeval y A = 0 := Subtype.ext (RingHom.mem_ker.mp hA)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q A = 0
  rw [hfac, AlgHom.comp_apply, hzero, map_zero]

theorem Relations.assemblyStep : Specialization → Relations := by
  intro hs p hp ι hι a hne halg
  rw [relations hs (cpAlg p) (fun x => mem_algebraicClosure_iff.mp x.property)
    (log ∘ a) (fun i => ⟨_, hne i, halg i, rfl⟩)]
  apply congrArg Ideal.span
  ext A
  refine exists_congr fun n => and_congr_right fun _ => ?_
  have hne' (i) (_ : i ∈ Finset.univ) : a i ^ n i ≠ 0 := zpow_ne_zero _ (hne i)
  rw [← log_eq_zero (Finset.prod_ne_zero_iff.mpr hne'), log_prod hne']
  simp [comb, log_zpow]

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Consequences_Specialization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal specialization

Proof à la Consequences §1: use independent logs to describe the log ring.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex

variable {p : ℕ} [Fact p.Prime]

/-- Independence over any coefficient field consisting of algebraic numbers. -/
lemma Independence.base (hi : Independence) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} {x : ι → ℂ_[p]} (hx : ∀ i, x i ∈ logs p)
    (hli : LinearIndependent ℚ x) :
    AlgebraicIndependent k x := by
  choose a hne halg ha using hx
  have : log ∘ a = x := funext ha
  subst x
  let i : k →+* cpAlg p :=
    (algebraMap k ℂ_[p]).codRestrict (cpAlg p) (fun y => mem_algebraicClosure_iff.mpr (hk y))
  let := i.toAlgebra
  have : IsScalarTower k (cpAlg p) ℂ_[p] :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (hi p _ a hne halg hli).restrictScalars i.injective

private lemma extend_additive {G E A : Type*} [AddCommGroup G] [AddCommGroup E]
    [AddCommGroup A] [DivisibleBy A ℤ] (g : G →+ E) (h : G →+ A)
    (hk : ∀ x, g x = 0 → h x = 0) :
    ∃ f : E →+ A, ∀ x, f (g x) = h x := by
  have hk' : g.rangeRestrict.ker ≤ h.ker := fun x hx =>
    hk x (congrArg Subtype.val (show g.rangeRestrict x = 0 from hx))
  let k := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨h, hk'⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    g.range.subtype Subtype.val_injective k
  refine ⟨f, fun x => (DFunLike.congr_fun hf (g.rangeRestrict x)).trans ?_⟩
  simp [k]

private local instance (priority := 2000) instSMulRatPadicComplex_solutions_r1abdbe_1 : SMul ℚ ℂ_[p] := Algebra.toSMul
theorem Specialization.assemblyStep : Independence → Specialization := by
  intro hi p hp k _ _ hk G _ A _ _ g h hker
  have := (algebraMap k ℂ_[p]).charZero
  let : Algebra ℚ A := RestrictScalars.algebra ℚ k A
  let := divByInt A
  obtain ⟨f, hf⟩ := extend_additive g h hker
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (logs p)
  let x : b → ℂ_[p] := Subtype.val
  have hind : AlgebraicIndependent k x :=
    Independence.base hi k hk (fun i => hb i.property) hli
  let R := Algebra.adjoin k (Set.range x)
  let φ : R →ₐ[k] A := (MvPolynomial.aeval (f ∘ x)).comp hind.aevalEquiv.symm.toAlgHom
  have hw (y : ℂ_[p]) (hy : y ∈ logs p) : ∃ z : R, R.val z = y ∧ φ z = f y := by
    have hy' : y ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hmem =>
      refine ⟨hind.aevalEquiv (MvPolynomial.X ⟨y, hmem⟩), ?_, ?_⟩
      · exact (hind.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X ..)
      · simp [φ, x]
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, ea, fa⟩ := ha
      obtain ⟨zb, eb, fb⟩ := hb
      exact ⟨za+zb, by rw [map_add, ea, eb], by rw [map_add, map_add, fa, fb]⟩
    | smul c y _ hy =>
      obtain ⟨z, ez, fz⟩ := hy
      exact ⟨c • z, by rw [map_rat_smul, ez], by rw [map_rat_smul, map_rat_smul, fz]⟩
  have hle : logRing p k ≤ R := by
    refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨z, rfl, _⟩ := hw y hy
    exact z.property
  refine ⟨φ.comp (Subalgebra.inclusion hle), fun y hy => ?_⟩
  obtain ⟨z, ez, fz⟩ := hw _ hy
  rw [AlgHom.comp_apply, ← hf, ← fz]
  exact congrArg φ (Subtype.ext ez.symm)

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_AlgebraicIndependence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic independence of p-adic logarithms -/

section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial NumberField

attribute [local instance 2000] Valued.completable

theorem logarithmRelationIdeal_oai :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z} :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Relations.assemblyStep (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assemblyStep @algebraicIndependent_logarithms)

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal_oai := @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal_oai
