-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled_s841
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:37:33.574306+00:00
-- url     : https://prove2.me/submissions/a02aa65c-d01e-4e80-b33d-c9235f71b3f3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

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
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_85.hex_5d.Def_OAIQ841OZ018
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_48.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_s841
import Theorems.hex_16.hex_be.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11415_s841
import Theorems.hex_5d.hex_15.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11424_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (k ⋆ₗ K b u 1) +ₗ K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

end Scale

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

/-- The two here may be a defeq cast form. -/
theorem npowTwo (x : ℝ) (n : ℕ) (e : x = 2) :
    0 < x ^ n ∧ L true (x ^ n) = n := by
  rw [e, npowLog]
  norm_num [L_eq, den]

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

section Natural
variable (m n : ℕ)

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

private theorem ec53842_526_1_29 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_526_1_42 :
    ∀ {f g : Nat → Real}, @Eq (Nat → Real) f g → ∀ (a : Nat), @Eq Real (f a) (g a) :=
  @congrFun' Nat Real

private theorem ec53842_526_1_71 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_526_1_80 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_526_1_91 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq Real a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Real Real

private theorem ec53842_526_1_104 :
    ∀ {f₁ f₂ : Real → Real} {a₁ a₂ : Real}, @Eq (Real → Real) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Real (f₁ a₁) (f₂ a₂) :=
  @congr Real Real

private theorem ec53842_526_1_117 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_526_1_170 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Real), @Eq Real a₁ a₂ → @Eq (Real → Real) (f a₁) (f a₂) :=
  @congrArg Real (Real → Real)

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_178 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_526_1_184 :
    ∀ {a₁ a₂ : Real} (f : Real → Nat → Real), @Eq Real a₁ a₂ → @Eq (Nat → Real) (f a₁) (f a₂) :=
  @congrArg Real (Nat → Real)

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_316 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_202 (nat_lit 1)

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_420 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_440 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s ec53842_526_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_454 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_462 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_595 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_624 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_637 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_526_1_369 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_659 :
    ∀ (n : Nat), @Eq Real ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) → And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Nat.cast Real Real.instNatCast n)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo ec53842_526_1_520

private theorem ec53842_526_1_713 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_526_1_537 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_537

private theorem ec53842_526_1_751 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s ec53842_526_1_369 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_784 :
    @Eq Real ec53842_526_1_520 ec53842_526_1_520 :=
  @Eq.refl Real ec53842_526_1_520

private theorem ec53842_526_1_792 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s ec53842_526_1_652 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_886 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_915 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_935 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_526_1_652 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_989 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_526_1_1362 :
    @LE.le Real Real.instLE ec53842_526_1_1329 ec53842_526_1_1329 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_1329

private theorem ec53842_526_1_1393 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true ec53842_526_1_1329

private theorem ec53842_526_1_1396 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 n x → @LT.lt Real Real.instLT ec53842_526_1_1329 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec53842_526_1_1329

private theorem ec53842_526_1_1420 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 → @LT.lt Real Real.instLT ec53842_526_1_1329 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329

private theorem ec53842_526_1_1435 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_1329 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_1329) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_1329) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_1329 (nat_lit 1048576)

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_526_1_2445 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_1696 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_526_1_2795 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_2361

private theorem ec53842_526_1_2808 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_2361

private theorem ec53842_526_1_2815 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 ec53842_526_1_222 ec53842_526_1_2361 :=
  ec53842_526_1_412 ec53842_526_1_2361

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3055 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_186 ec53842_526_1_2687 :=
  ec53842_526_1_440 ec53842_526_1_2687

private theorem ec53842_526_1_3056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_2687

private theorem ec53842_526_1_3142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3162 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_214 ec53842_526_1_2717 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3703 :
    @LE.le Real Real.instLE ec53842_526_1_3673 ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_3673

private theorem ec53842_526_1_3728 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE x ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_3673

private theorem ec53842_526_1_3769 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE y ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_3673

private theorem ec53842_526_1_3784 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3793 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673

private theorem ec53842_526_1_3794 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3799 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_3673 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_3673) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_3673) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_3673 (nat_lit 1048576)

private theorem ec53842_526_1_3812 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 1)

private theorem ec53842_526_1_3828 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 1)

private theorem ec53842_526_1_3831 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 2)

private theorem ec53842_526_1_3834 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 0)

private theorem ec53842_526_1_3835 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 3)

private theorem ec53842_526_1_3843 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 0)

private theorem ec53842_526_1_3844 :
    @LE.le Real Real.instLE ec53842_526_1_515 ec53842_526_1_1576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_1576 ec53842_526_1_515 ec53842_526_1_2354

private theorem ec53842_526_1_3864 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 2)

private theorem ec53842_526_1_4020 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  ec53842_526_1_713 ec53842_526_1_3673

private theorem ec53842_526_1_4432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_222 ec53842_526_1_4236 :=
  ec53842_526_1_412 ec53842_526_1_4236

private theorem ec53842_526_1_4438 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_4236

private theorem ec53842_526_1_4462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_4236

private theorem ec53842_526_1_4936 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_2361 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815

private theorem ec53842_526_1_4947 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_369 ec53842_526_1_4829 :=
  ec53842_526_1_751 ec53842_526_1_4829

private theorem ec53842_526_1_4958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 d t :=
  ec53842_526_1_595 ec53842_526_1_4829

private theorem ec53842_526_1_4967 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  ec53842_526_1_624 ec53842_526_1_4829

private theorem ec53842_526_1_4972 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  ec53842_526_1_602 ec53842_526_1_4829

private theorem ec53842_526_1_4980 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4952

private theorem ec53842_526_1_4985 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4952 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4952

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5354 :
    ∀ (i : Nat), ec53842_526_1_4005 i → ec53842_526_1_4005 i :=
  @ec53842_526_1_262 ec53842_526_1_4005 ec53842_526_1_4189

private theorem ec53842_526_1_5588 :
    @LE.le Real Real.instLE ec53842_526_1_3282 ec53842_526_1_3673 :=
  ec53842_526_1_3769 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703

private theorem ec53842_526_1_5854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432

private theorem ec53842_526_1_6052 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4958 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947

private theorem ec53842_526_1_6101 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1576 (ec53842_526_1_3728 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6110 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1804) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1804 (ec53842_526_1_3769 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4958 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_526_1_6332 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 (ec53842_526_1_367 ec53842_526_1_2361 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_2812) (ec53842_526_1_2795 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_2812 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_2812 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_2812 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_2812) (ec53842_526_1_2808 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4936) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_2812 ec53842_526_1_512 ec53842_526_1_1329 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_2812 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_2795 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4936)) (ec53842_526_1_2808 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815) (ec53842_526_1_1435 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_1329 ec53842_526_1_539 ec53842_526_1_342 ec53842_526_1_1362)).1)))

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))

private theorem ec53842_526_1_6377 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (ec53842_526_1_367 ec53842_526_1_4236 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_4428) (ec53842_526_1_4438 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4428 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4428 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_4428 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_4428) (ec53842_526_1_4462 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4428 ec53842_526_1_512 ec53842_526_1_3673 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4428 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4438 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854)) (ec53842_526_1_4462 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (ec53842_526_1_3799 ec53842_526_1_335 (ec53842_526_1_3728 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703)).1)))

private theorem ec53842_526_1_6388 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 :=
  ec53842_526_1_637 ec53842_526_1_4829 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_3673 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_4952 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4972 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4967 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4952 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4952 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4985 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4980 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4967 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4972 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052) ec53842_526_1_3844)) (ec53842_526_1_4985 ec53842_526_1_1644 ec53842_526_1_3673 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4980 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4967 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052)) (ec53842_526_1_4972 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) ec53842_526_1_6101))

private theorem ec53842_526_1_6426 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3835 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6437 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_228)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_228

private theorem ec53842_526_1_6450 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3831 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6458 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.2

private theorem ec53842_526_1_6466 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).2

private theorem ec53842_526_1_6468 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_526_1_140 s)

private theorem ec53842_526_1_6474 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4751 ec53842_526_1_5352) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6466 s genericMarker).2

private theorem ec53842_526_1_6476 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_140 s) ec53842_526_1_6377

private theorem ec53842_526_1_6487 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_271 ec53842_526_1_1809 ec53842_526_1_2188) (ec53842_526_1_271 ec53842_526_1_1771 ec53842_526_1_2160)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.2.1.1.1

private theorem ec53842_526_1_6507 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ @Fintype.card_pos b inst inst_1

private theorem ec53842_526_1_6520 :
    ∀ (s : Nat), ec53842_526_1_3857 (ec53842_526_1_140 s) → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_3857 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_526_1_6541 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6456 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6456 s)

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6549 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LE.le Real Real.instLE ec53842_526_1_506 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_506 s).2

private theorem ec53842_526_1_6555 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_1604 s) B

private theorem ec53842_526_1_6565 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3828 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6566 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6479 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6479 s))) (ec53842_526_1_6479 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6479 s)

private theorem ec53842_526_1_6571 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6496 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6496 s))) (ec53842_526_1_6496 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6496 s)

private theorem ec53842_526_1_6581 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3864 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6582 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_140 s) ec53842_526_1_786

private theorem ec53842_526_1_6590 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s))) :=
  fun (s : Nat) ↦ ec53842_526_1_659 (ec53842_526_1_6456 s) ec53842_526_1_784

private theorem ec53842_526_1_6604 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6502 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6605 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6502 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6614 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53842_526_1_244 (ec53842_526_1_6459 b inst))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53842_526_1_244) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53842_526_1_244 (ec53842_526_1_6459 b inst)

private theorem ec53842_526_1_6618 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6605 s).2

private theorem ec53842_526_1_6619 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6496 s))) (ec53842_526_1_6496 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6571 s).2

private theorem ec53842_526_1_6620 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6549 s).2.1

private theorem ec53842_526_1_6621 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6590 s).2

private theorem ec53842_526_1_6624 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).1

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6656 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_6459 b inst) s hb

private theorem ec53842_526_1_6709 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6740 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6523 s) ec53842_526_1_6377

private theorem ec53842_526_1_6758 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_526_1_6522 s)).2.1

private theorem ec53842_526_1_6765 :
    ∀ (s : Nat) (f : Real → Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6536 s) → @Eq Real (f (OAI.NumberTheory.Transcendence.LoopD.ampFrame s)) (f (ec53842_526_1_6536 s)) :=
  fun (s : Nat) ↦ @ec53842_526_1_91 (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (ec53842_526_1_6536 s)

private theorem ec53842_526_1_6767 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3843 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6782 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3812 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6788 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6586 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6586 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6586 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (@LE.le Real Real.instLE (ec53842_526_1_6586 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_526_1_6586 s)

private theorem ec53842_526_1_6800 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).2.2.2.2

private theorem ec53842_526_1_6809 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6788 s).1

private theorem ec53842_526_1_6811 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6589 s) B

private theorem ec53842_526_1_6831 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6889 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6726 s) ec53842_526_1_6377

private theorem ec53842_526_1_6897 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_225 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6904 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_295 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6910 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3834 (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6928 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6750 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_526_1_6750 s B)

private theorem ec53842_526_1_6938 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6524 b inst)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6514 s))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s)

private theorem ec53842_526_1_6941 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).1

private theorem ec53842_526_1_6957 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_526_1_6647 s)).2.1

private theorem ec53842_526_1_6959 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).2.1

private theorem ec53842_526_1_6964 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6897 s).2.1

private theorem ec53842_526_1_6965 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6468 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_6966 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_220)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_220 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_7000 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) ↦ @ec53842_526_1_80 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7008 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_4020 (ec53842_526_1_6814 s) ec53842_526_1_6388

private theorem ec53842_526_1_7028 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6800 s).2.2.2.2.2.2.1

private theorem ec53842_526_1_7033 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6520 s (ec53842_526_1_5354 s (ec53842_526_1_6474 s genericMarker).2)

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7049 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) (ec53842_526_1_6602 s)

private theorem ec53842_526_1_7064 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_652 (ec53842_526_1_6990 s) :=
  fun (s : Nat) ↦ ec53842_526_1_792 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7067 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_915 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7072 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_989 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7073 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_886 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7075 :
    ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_560 (ec53842_526_1_6519 b inst)) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_560 (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_244)

private theorem ec53842_526_1_7078 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LE.le Real Real.instLE (ec53842_526_1_6602 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_526_1_6602 s) ec53842_526_1_198 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_7081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7085 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7098 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7110 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7133 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7137 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_7078 s).2.1

private theorem ec53842_526_1_7175 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6450 s (ec53842_526_1_7033 s genericMarker)

private theorem ec53842_526_1_7179 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6480 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_526_1_6480 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5000))).1

private theorem ec53842_526_1_7193 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7228 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)

private theorem ec53842_526_1_7254 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_526_1_2355) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_2355 Bool.true (nat_lit 9)

private theorem ec53842_526_1_7256 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6513 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7264 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).1 ((ec53842_526_1_6549 s).1 ec53842_526_1_6338) (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7292 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_1368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_2562 ec53842_526_1_1368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_2562 ec53842_526_1_1368 Bool.true Bool.true

private theorem ec53842_526_1_7329 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1393 (nat_lit 2) (ec53842_526_1_140 s) (@id (ec53842_526_1_1513 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_1809 ec53842_526_1_2188 s (ec53842_526_1_6487 s genericMarker).1))

private theorem ec53842_526_1_7362 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6476 s (ec53842_526_1_6426 s (ec53842_526_1_7033 s genericMarker))

private theorem ec53842_526_1_7370 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).1 (ec53842_526_1_6605 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7391 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6581 s (ec53842_526_1_7175 s genericMarker)

private theorem ec53842_526_1_7398 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6565 s (ec53842_526_1_7175 s genericMarker)

private theorem ec53842_526_1_7456 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)

private theorem ec53842_526_1_7503 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6451 s B) (ec53842_526_1_6664 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_526_1_29 (ec53842_526_1_6451 s) (ec53842_526_1_6664 s) (@ec53842_526_1_170 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_526_1_6589 s) ec53842_526_1_473 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_526_1_7525 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1393 (nat_lit 1) (ec53842_526_1_6522 s) (ec53842_526_1_7329 s genericMarker)

private theorem ec53842_526_1_7598 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7264 s B hB)

private theorem ec53842_526_1_7604 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_558 (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_558 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_526_1_558 ec53842_526_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_303))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_526_1_303 (ec53842_526_1_6459 b inst) (ec53842_526_1_6507 b inst inst_1)).1

private theorem ec53842_526_1_7658 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7049 s (ec53842_526_1_6590 s).1 (ec53842_526_1_7193 s)

private theorem ec53842_526_1_7669 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7370 s B hB)

private theorem ec53842_526_1_7670 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_374 ec53842_526_1_3519 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)

private theorem ec53842_526_1_7672 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6501 s ec53842_526_1_198) (ec53842_526_1_6639 s ec53842_526_1_198) :=
  fun (s : Nat) ↦ @ec53842_526_1_42 (ec53842_526_1_6501 s) (ec53842_526_1_6639 s) (@ec53842_526_1_184 (ec53842_526_1_6457 s) (ec53842_526_1_6602 s) ec53842_526_1_1034 (ec53842_526_1_7000 s)) ec53842_526_1_198

private theorem ec53842_526_1_7699 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6776 s p B b inst)) (ec53842_526_1_140 (ec53842_526_1_6933 s b inst)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) ↦ @ec53842_526_1_80 (ec53842_526_1_6776 s p B b inst) (ec53842_526_1_6933 s b inst) ec53842_526_1_140 (@ec53842_526_1_71 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) (ec53842_526_1_6601 b inst) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s))

private theorem ec53842_526_1_7727 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6740 s (ec53842_526_1_7391 s genericMarker)))

private theorem ec53842_526_1_7735 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7740 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1116 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7742 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7753 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_1116 (ec53842_526_1_7707 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7756 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7758 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7763 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7764 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7767 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7774 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7800 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) ec53842_526_1_335 ec53842_526_1_1243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1243) :=
  fun (s : Nat) ↦ ec53842_526_1_7774 s ec53842_526_1_335 ec53842_526_1_1243

private theorem ec53842_526_1_7869 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1499 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7873 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1499 (ec53842_526_1_7831 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7874 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7875 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7878 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_245 ec53842_526_1_1852 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)

private theorem ec53842_526_1_7884 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7888 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7889 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7892 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).1 (ec53842_526_1_7370 s B hB) ((ec53842_526_1_6788 s).2.1 (ec53842_526_1_6571 s).1)

private theorem ec53842_526_1_7896 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7900 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7902 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7904 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7918 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) ec53842_526_1_335 ec53842_526_1_1539 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1539) :=
  fun (s : Nat) ↦ ec53842_526_1_7902 s ec53842_526_1_335 ec53842_526_1_1539

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7937 :
    ∀ (s : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (ec53842_526_1_6523 s) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) y) (Nat.add k l) :=
  fun (s : Nat) ↦ ec53842_526_1_7884 s (ec53842_526_1_6523 s)

private theorem ec53842_526_1_8017 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_133 ec53842_526_1_999 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)

private theorem ec53842_526_1_8051 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8054 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8055 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_703 (ec53842_526_1_8020 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8056 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8061 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8066 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8074 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8103 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6425 s p)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_80 (ec53842_526_1_6425 s p) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8112 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7892 s B hB)

private theorem ec53842_526_1_8187 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7072 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s)

private theorem ec53842_526_1_8263 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) :=
  fun (s : Nat) (B : Real) ↦ @Eq.trans Real (ec53842_526_1_6429 s B) (ec53842_526_1_6564 s B (ec53842_526_1_6586 s)) (ec53842_526_1_7148 s B) (OAI.NumberTheory.Transcendence.LoopD.hcap_def s B) (@ec53842_526_1_29 (ec53842_526_1_6564 s B) (ec53842_526_1_6855 s B) (@ec53842_526_1_170 (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) ec53842_526_1_634 (ec53842_526_1_7503 s B)) (ec53842_526_1_6586 s))

private theorem ec53842_526_1_8561 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_939 (ec53842_526_1_7596 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s)

private theorem ec53842_526_1_8590 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_526_1_1167) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_1167 Bool.true (nat_lit 20971071) (ec53842_526_1_7133 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7052 s)) (ec53842_526_1_8187 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_526_1_8593 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8595 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_2022 (ec53842_526_1_8588 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8597 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8598 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8599 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8602 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8603 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8604 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8605 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8606 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8607 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8608 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8615 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) ec53842_526_1_335 ec53842_526_1_2199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2199) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8599 s B ec53842_526_1_335 ec53842_526_1_2199

private theorem ec53842_526_1_8632 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1276 (ec53842_526_1_7689 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)

private theorem ec53842_526_1_8634 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8636 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_2114 (ec53842_526_1_8627 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8637 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8638 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8639 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8641 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8642 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8643 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8644 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8645 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8646 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8647 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8651 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) ec53842_526_1_335 ec53842_526_1_2205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2205) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8643 s B ec53842_526_1_335 ec53842_526_1_2205

private theorem ec53842_526_1_8664 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_1144 ec53842_526_1_1438) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7133 s ec53842_526_1_537 (ec53842_526_1_6814 s) ec53842_526_1_1144 ec53842_526_1_1438 (ec53842_526_1_7085 s ec53842_526_1_335 ec53842_526_1_1012 (nat_lit 2097152) (ec53842_526_1_7067 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s))) (ec53842_526_1_7072 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s))

private theorem ec53842_526_1_8716 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8719 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8720 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) d t :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8721 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8722 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8723 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8724 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8725 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8726 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8729 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8730 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8732 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 ec53842_526_1_614) :=
  fun (s : Nat) ↦ ec53842_526_1_7735 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s)

private theorem ec53842_526_1_8733 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8734 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8736 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_614 (ec53842_526_1_7429 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s)

private theorem ec53842_526_1_8770 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (ec53842_526_1_7557 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8054 s B ec53842_526_1_455 (ec53842_526_1_7557 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)

private theorem ec53842_526_1_8771 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_455 (ec53842_526_1_7702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_455 (ec53842_526_1_7557 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)

private theorem ec53842_526_1_8795 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_4918 Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_935 (ec53842_526_1_6990 s) ec53842_526_1_4918 ec53842_526_1_2433 (ec53842_526_1_6814 s) ec53842_526_1_2300 ec53842_526_1_1406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7052 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1211 ec53842_526_1_1424 (ec53842_526_1_7072 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (ec53842_526_1_7081 s ec53842_526_1_1638 ec53842_526_1_1286 (nat_lit 64) (ec53842_526_1_7072 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)))) (ec53842_526_1_7067 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8866 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1158 (ec53842_526_1_7574 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s)

private theorem ec53842_526_1_8907 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_407 (ec53842_526_1_7020 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)

private theorem ec53842_526_1_8962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_293 ec53842_526_1_2731 :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)

private theorem ec53842_526_1_8968 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 ec53842_526_1_872) :=
  fun (s : Nat) ↦ ec53842_526_1_7875 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s)

private theorem ec53842_526_1_8970 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_872 (ec53842_526_1_7386 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s)

private theorem ec53842_526_1_8990 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_203 (ec53842_526_1_7606 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_203 (ec53842_526_1_6750 s B) (ec53842_526_1_7606 s B) (ec53842_526_1_8771 s B)

private theorem ec53842_526_1_9025 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_19 ec53842_526_1_890 :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s)

private theorem ec53842_526_1_9032 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_3446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_3535 ec53842_526_1_3446) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_3535 ec53842_526_1_3446 Bool.true Bool.true (ec53842_526_1_7110 s ec53842_526_1_1514 ec53842_526_1_2568 Bool.false Bool.true (ec53842_526_1_7098 s ec53842_526_1_1349 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7052 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1140 (nat_lit 0) (ec53842_526_1_7067 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7052 s)) ec53842_526_1_1048)) (ec53842_526_1_7098 s ec53842_526_1_2400 Bool.true (nat_lit 63) (ec53842_526_1_7133 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1444 ec53842_526_1_1222 (ec53842_526_1_7085 s ec53842_526_1_1638 ec53842_526_1_1274 (nat_lit 10) (ec53842_526_1_7067 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s))) (ec53842_526_1_7081 s ec53842_526_1_335 ec53842_526_1_918 (nat_lit 7) (ec53842_526_1_8187 s)) ec53842_526_1_6331)))

private theorem ec53842_526_1_9043 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_718 (ec53842_526_1_7195 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)

private theorem ec53842_526_1_9047 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1964 (ec53842_526_1_8555 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B)

private theorem ec53842_526_1_9049 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7735 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200)) (ec53842_526_1_9025 s)

private theorem ec53842_526_1_9058 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_110 (ec53842_526_1_7511 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_110 (ec53842_526_1_6486 s B) (ec53842_526_1_7511 s B) (ec53842_526_1_8990 s B)

private theorem ec53842_526_1_9065 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1935 (ec53842_526_1_8614 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B) (ec53842_526_1_8636 s B)

private theorem ec53842_526_1_9066 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) (ec53842_526_1_6479 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 ec53842_526_1_1935) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8638 s B ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B) (ec53842_526_1_8636 s B)

private theorem ec53842_526_1_9068 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_427 (ec53842_526_1_7006 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s)

private theorem ec53842_526_1_9111 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_282 ec53842_526_1_2747 :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)

private theorem ec53842_526_1_9127 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_75 ec53842_526_1_1000 :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s)

private theorem ec53842_526_1_9129 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2985 (ec53842_526_1_8685 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst)

private theorem ec53842_526_1_9139 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7875 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100)) (ec53842_526_1_9127 s)

private theorem ec53842_526_1_9149 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1801 (ec53842_526_1_8527 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)

private theorem ec53842_526_1_9172 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1807 (ec53842_526_1_8548 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1807 (ec53842_526_1_7287 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B)

private theorem ec53842_526_1_9217 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1647 (ec53842_526_1_8368 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1647 (ec53842_526_1_6680 s B) (ec53842_526_1_8368 s B) (ec53842_526_1_9149 s B)

private theorem ec53842_526_1_9227 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2862 (ec53842_526_1_8676 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)

private theorem ec53842_526_1_9246 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1626 (ec53842_526_1_8393 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)

private theorem ec53842_526_1_9256 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6889 s (ec53842_526_1_6782 s (ec53842_526_1_7398 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_7008 s (ec53842_526_1_6910 s (ec53842_526_1_6767 s (ec53842_526_1_7398 s genericMarker)))))) (ec53842_526_1_8590 s)))))

private theorem ec53842_526_1_9283 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1532 (ec53842_526_1_8264 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B) (ec53842_526_1_9217 s B)

private theorem ec53842_526_1_9284 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 ec53842_526_1_1532) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8593 s B ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B) (ec53842_526_1_9217 s B)

private theorem ec53842_526_1_9310 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1593 (ec53842_526_1_8157 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1593 (ec53842_526_1_7481 s B) (ec53842_526_1_8157 s B) (ec53842_526_1_9246 s B)

private theorem ec53842_526_1_9323 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2732 (ec53842_526_1_8662 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)

private theorem ec53842_526_1_9332 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1413 (ec53842_526_1_8230 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B)

private theorem ec53842_526_1_9358 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1501 (ec53842_526_1_7985 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1501 (ec53842_526_1_6930 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)

private theorem ec53842_526_1_9384 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1303 (ec53842_526_1_8145 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)

private theorem ec53842_526_1_9392 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2594 (ec53842_526_1_8649 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)

private theorem ec53842_526_1_9399 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1339 (ec53842_526_1_7916 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B)

private theorem ec53842_526_1_9415 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1192 (ec53842_526_1_7971 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1192 (ec53842_526_1_6930 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)

private theorem ec53842_526_1_9429 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1189 (ec53842_526_1_7816 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B)

private theorem ec53842_526_1_9445 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2493 (ec53842_526_1_8617 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2493 (ec53842_526_1_6806 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)

private theorem ec53842_526_1_9446 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_839 (ec53842_526_1_7912 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B)

private theorem ec53842_526_1_9456 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_984 (ec53842_526_1_7701 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)

private theorem ec53842_526_1_9468 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_733 (ec53842_526_1_7423 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_733 (ec53842_526_1_7591 s B) (ec53842_526_1_7423 s) (ec53842_526_1_9446 s B)

private theorem ec53842_526_1_9478 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_625 (ec53842_526_1_7580 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)

private theorem ec53842_526_1_9482 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2414 (ec53842_526_1_8558 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2414 (ec53842_526_1_7170 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)

private theorem ec53842_526_1_9484 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_421 (ec53842_526_1_7134 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B)

private theorem ec53842_526_1_9497 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_396 (ec53842_526_1_7488 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B)

private theorem ec53842_526_1_9499 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_227 (ec53842_526_1_6891 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B)

private theorem ec53842_526_1_9505 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_194 (ec53842_526_1_7087 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B)

private theorem ec53842_526_1_9507 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_111 ec53842_526_1_827 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B)

private theorem ec53842_526_1_9508 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2204 (ec53842_526_1_8489 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst) (ec53842_526_1_9482 s b inst)

private theorem ec53842_526_1_9509 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (ec53842_526_1_6794 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 ec53842_526_1_2204) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst) (ec53842_526_1_9482 s b inst)

private theorem ec53842_526_1_9519 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8593 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475368975085586025587033899021110800)) (ec53842_526_1_9507 s B)

private theorem ec53842_526_1_9520 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_73 ec53842_526_1_1006 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B)

private theorem ec53842_526_1_9525 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2199) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8615 s B (nat_lit 1048576) (ec53842_526_1_9519 s B)

private theorem ec53842_526_1_9526 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2064 (ec53842_526_1_8297 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)

private theorem ec53842_526_1_9528 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8638 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350391355958890400)) (ec53842_526_1_9520 s B)

private theorem ec53842_526_1_9532 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2205) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8651 s B (nat_lit 1048576) (ec53842_526_1_9528 s B)

private theorem ec53842_526_1_9539 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1928 (ec53842_526_1_8194 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst)

private theorem ec53842_526_1_9550 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1748 (ec53842_526_1_8102 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst)

private theorem ec53842_526_1_9560 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1687 (ec53842_526_1_8025 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst)

private theorem ec53842_526_1_9561 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 ec53842_526_1_1687) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst)

private theorem ec53842_526_1_9573 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1534 (ec53842_526_1_7861 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1534 (ec53842_526_1_7090 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)

private theorem ec53842_526_1_9584 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1497 (ec53842_526_1_7798 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)

private theorem ec53842_526_1_9593 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1327 (ec53842_526_1_7718 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst)

private theorem ec53842_526_1_9601 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1098 (ec53842_526_1_7685 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst)

private theorem ec53842_526_1_9610 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_814 (ec53842_526_1_7628 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst)

private theorem ec53842_526_1_9619 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 ec53842_526_1_588) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst) (ec53842_526_1_9610 s b inst)

private theorem ec53842_526_1_9620 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_588 (ec53842_526_1_7582 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst) (ec53842_526_1_9610 s b inst)

private theorem ec53842_526_1_9627 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_430 (ec53842_526_1_7489 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst) (ec53842_526_1_9620 s b inst)

private theorem ec53842_526_1_9628 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3125 ec53842_526_1_430) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8721 s b inst ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst) (ec53842_526_1_9620 s b inst)

private theorem ec53842_526_1_9638 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_305 (ec53842_526_1_7086 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)

private theorem ec53842_526_1_9645 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_32 ec53842_526_1_870 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)

private theorem ec53842_526_1_9651 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 (nat_lit 1)) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304)) (ec53842_526_1_9645 s b inst)

private theorem ec53842_526_1_9660 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3187) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8723 s b inst ec53842_526_1_335 ec53842_526_1_3187 (nat_lit 1048576) (ec53842_526_1_9651 s b inst)

private theorem ec53842_526_1_9786 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real ec53842_526_1_1696 ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3229 ec53842_526_1_3489) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8725 s b inst ec53842_526_1_335 ec53842_526_1_1696 ec53842_526_1_3229 ec53842_526_1_3489 (ec53842_526_1_8721 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304)) (ec53842_526_1_9645 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst) (ec53842_526_1_9620 s b inst))

private theorem ec53842_526_1_9787 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3229 ec53842_526_1_3489) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9786 s b inst ec53842_526_1_2445

private theorem ec53842_526_1_9811 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 285768104748348472614727973933)) ec53842_526_1_4824) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_4824 Bool.false (nat_lit 285768104748348472614727973933) (ec53842_526_1_9787 s b inst)

private theorem ec53842_526_1_9828 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5433 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4847 ec53842_526_1_5433) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_4847 ec53842_526_1_5433 Bool.false Bool.false (ec53842_526_1_9811 s b inst)

private theorem ec53842_526_1_9837 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_4779 ec53842_526_1_5841) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_4779 ec53842_526_1_5841 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_4741 Bool.false (nat_lit 3276799) (ec53842_526_1_8606 s B (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2760 ec53842_526_1_3578 (ec53842_526_1_8604 s B (ec53842_526_1_6523 s) ec53842_526_1_2603 (nat_lit 30000) (ec53842_526_1_8597 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B))) (ec53842_526_1_8593 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B)) (ec53842_526_1_6959 s))) (ec53842_526_1_8603 s B ec53842_526_1_4637 ec53842_526_1_5349 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_4573 Bool.false (nat_lit 99) (ec53842_526_1_8605 s B (ec53842_526_1_6510 s) (ec53842_526_1_6500 s) ec53842_526_1_3463 ec53842_526_1_2339 (ec53842_526_1_8597 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)) (ec53842_526_1_8593 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B)) (ec53842_526_1_6620 s))) (ec53842_526_1_8608 s B ec53842_526_1_5322 Bool.true (nat_lit 49) (ec53842_526_1_8602 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6650 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6502 s) ec53842_526_1_512) ec53842_526_1_3656 ec53842_526_1_4437 (ec53842_526_1_8604 s B (ec53842_526_1_6650 s) ec53842_526_1_3553 (nat_lit 65536) (ec53842_526_1_8597 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B))) (ec53842_526_1_8607 s B (ec53842_526_1_6502 s) ec53842_526_1_512 ec53842_526_1_3339 ec53842_526_1_2415 (ec53842_526_1_9284 s B) (ec53842_526_1_9525 s B)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6502 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 15000))).1))))

private theorem ec53842_526_1_9846 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_2557 ec53842_526_1_5540) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_2557 ec53842_526_1_5540 Bool.true Bool.true (ec53842_526_1_8608 s B ec53842_526_1_2395 Bool.true (nat_lit 118842243771396506287236710347571129) (ec53842_526_1_8602 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8596 s B)) (ec53842_526_1_9519 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8603 s B ec53842_526_1_4072 ec53842_526_1_4782 Bool.true Bool.false (ec53842_526_1_8602 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2675 ec53842_526_1_2413 (ec53842_526_1_8604 s B ec53842_526_1_1638 ec53842_526_1_2501 (nat_lit 100) (ec53842_526_1_8597 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B))) (ec53842_526_1_8615 s B (nat_lit 70) (ec53842_526_1_9519 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec53842_526_1_8608 s B ec53842_526_1_4743 Bool.false (nat_lit 99) (ec53842_526_1_8606 s B (ec53842_526_1_6502 s) (ec53842_526_1_6779 s) ec53842_526_1_3293 ec53842_526_1_3101 (ec53842_526_1_8597 s B ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B) (ec53842_526_1_9217 s B)) (ec53842_526_1_8593 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)) (ec53842_526_1_6618 s))))

private theorem ec53842_526_1_9861 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) ec53842_526_1_6062 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5732 ec53842_526_1_6062) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_5732 ec53842_526_1_6062 Bool.true Bool.true (ec53842_526_1_9846 s B)

private theorem ec53842_526_1_9886 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_4940 ec53842_526_1_5469) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_4940 ec53842_526_1_5469 Bool.false Bool.false (ec53842_526_1_8641 s B ec53842_526_1_4893 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_6791 s) (ec53842_526_1_6479 s) ec53842_526_1_3412 ec53842_526_1_3589 (ec53842_526_1_8637 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)) (ec53842_526_1_9066 s B) (ec53842_526_1_6566 s).2)) (ec53842_526_1_8647 s B ec53842_526_1_4482 ec53842_526_1_4252 Bool.false Bool.false (ec53842_526_1_8641 s B ec53842_526_1_4382 Bool.false (nat_lit 6553599) (ec53842_526_1_8642 s B (ec53842_526_1_6673 s) (ec53842_526_1_6712 s) ec53842_526_1_3069 ec53842_526_1_2494 (ec53842_526_1_8645 s B (ec53842_526_1_6523 s) ec53842_526_1_2966 (nat_lit 10) (ec53842_526_1_8637 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B))) (ec53842_526_1_8638 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B)) (ec53842_526_1_6966 s))) (ec53842_526_1_8641 s B ec53842_526_1_4141 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_6837 s) (ec53842_526_1_6821 s) ec53842_526_1_2318 ec53842_526_1_2750 (ec53842_526_1_8637 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B)) (ec53842_526_1_8637 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)) (ec53842_526_1_6809 s))))

private theorem ec53842_526_1_9957 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5174 ec53842_526_1_5289) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_5174 ec53842_526_1_5289 Bool.true Bool.false (ec53842_526_1_8641 s B ec53842_526_1_5139 Bool.true (nat_lit 65535999) (ec53842_526_1_8639 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3174 ec53842_526_1_4283 (ec53842_526_1_8645 s B (ec53842_526_1_6726 s) ec53842_526_1_3115 (nat_lit 65536) (ec53842_526_1_8637 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B))) (ec53842_526_1_8644 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3034 ec53842_526_1_2303 (ec53842_526_1_8638 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B)) (ec53842_526_1_9532 s B)) (ec53842_526_1_7727 s genericMarker))) (ec53842_526_1_8641 s B ec53842_526_1_5258 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_7287 s B) (ec53842_526_1_7385 s B) ec53842_526_1_3486 ec53842_526_1_4385 (ec53842_526_1_8637 s B ec53842_526_1_1807 (ec53842_526_1_7287 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B)) (ec53842_526_1_8644 s B (ec53842_526_1_6930 s B) (ec53842_526_1_6837 s) ec53842_526_1_3224 ec53842_526_1_2351 (ec53842_526_1_8638 s B ec53842_526_1_1501 (ec53842_526_1_6930 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)) (ec53842_526_1_8638 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B))) (ec53842_526_1_8112 s B hB)))

private theorem ec53842_526_1_9980 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5307 ec53842_526_1_5057) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8603 s B ec53842_526_1_5307 ec53842_526_1_5057 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_5285 Bool.false (nat_lit 99) (ec53842_526_1_8606 s B (ec53842_526_1_7070 s B) (ec53842_526_1_6930 s B) ec53842_526_1_4694 ec53842_526_1_2988 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8596 s B) (ec53842_526_1_6779 s) (ec53842_526_1_6445 B) ec53842_526_1_3107 ec53842_526_1_3223 (ec53842_526_1_8597 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)) (ec53842_526_1_8597 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B))) (ec53842_526_1_8593 s B ec53842_526_1_1192 (ec53842_526_1_6930 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)) (ec53842_526_1_7669 s B hB))) (ec53842_526_1_8608 s B ec53842_526_1_5016 Bool.true (nat_lit 98303999999) (ec53842_526_1_8602 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2973 ec53842_526_1_4111 (ec53842_526_1_8604 s B (ec53842_526_1_6726 s) ec53842_526_1_2864 (nat_lit 65536) (ec53842_526_1_8597 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B))) (ec53842_526_1_8607 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2658 ec53842_526_1_2415 (ec53842_526_1_8593 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B)) (ec53842_526_1_9525 s B)) (ec53842_526_1_7727 s genericMarker)))

private theorem ec53842_526_1_10008 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4197 ec53842_526_1_5091) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8733 s b inst (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) ec53842_526_1_4197 ec53842_526_1_5091 (ec53842_526_1_8722 s b inst (ec53842_526_1_6866 s) ec53842_526_1_4170 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6647 s) ec53842_526_1_512 ec53842_526_1_4112 ec53842_526_1_3334 (ec53842_526_1_8716 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst)) (ec53842_526_1_9660 s b inst))

private theorem ec53842_526_1_10020 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4197 ec53842_526_1_5091) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10008 s b inst (ec53842_526_1_6957 s (ec53842_526_1_6831 s (ec53842_526_1_1420 (ec53842_526_1_6647 s) ec53842_526_1_6332 (ec53842_526_1_1396 (nat_lit 1) (ec53842_526_1_6647 s) (ec53842_526_1_7525 s genericMarker)))))

private theorem ec53842_526_1_10039 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 544258255740731391)) ec53842_526_1_5692) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5692 Bool.true (nat_lit 544258255740731391) (ec53842_526_1_10020 s genericMarker b inst)

private theorem ec53842_526_1_10096 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4161 ec53842_526_1_5078) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8733 s b inst (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_4161 ec53842_526_1_5078 (ec53842_526_1_8722 s b inst (ec53842_526_1_6647 s) ec53842_526_1_4091 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_4057 ec53842_526_1_3334 (ec53842_526_1_9561 s b inst) (ec53842_526_1_9660 s b inst))

private theorem ec53842_526_1_10100 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4161 ec53842_526_1_5078) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10096 s b inst (ec53842_526_1_6758 s (ec53842_526_1_6709 s (ec53842_526_1_1420 (ec53842_526_1_6522 s) ec53842_526_1_6332 (ec53842_526_1_1396 (nat_lit 2) (ec53842_526_1_6522 s) (ec53842_526_1_7329 s genericMarker)))))

private theorem ec53842_526_1_10116 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 8304721919871)) ec53842_526_1_5666) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5666 Bool.true (nat_lit 8304721919871) (ec53842_526_1_10100 s genericMarker b inst)

private theorem ec53842_526_1_10131 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5704 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5684 ec53842_526_1_5704) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5684 ec53842_526_1_5704 Bool.true Bool.true (ec53842_526_1_10116 s genericMarker b inst)

private theorem ec53842_526_1_10170 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5372 ec53842_526_1_6066) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5372 ec53842_526_1_6066 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5358 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_7090 s b inst) (ec53842_526_1_7170 s b inst) ec53842_526_1_3977 ec53842_526_1_4313 (ec53842_526_1_8721 s b inst ec53842_526_1_1534 (ec53842_526_1_7090 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2414 (ec53842_526_1_7170 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6981 s b inst) (ec53842_526_1_7053 s b inst) (ec53842_526_1_6938 s b inst)))) (ec53842_526_1_8724 s b inst ec53842_526_1_5489 ec53842_526_1_5563 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5470 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6707 s) (ec53842_526_1_6794 s) ec53842_526_1_4449 ec53842_526_1_4285 (ec53842_526_1_8721 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)) (ec53842_526_1_9509 s b inst) (ec53842_526_1_7256 s))) (ec53842_526_1_8726 s b inst ec53842_526_1_5530 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6469 s) (ec53842_526_1_6707 s) ec53842_526_1_4520 ec53842_526_1_4444 (ec53842_526_1_8721 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)) (ec53842_526_1_6621 s))))

private theorem ec53842_526_1_10179 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6189 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6195 ec53842_526_1_6189) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6195 ec53842_526_1_6189 Bool.false Bool.false (ec53842_526_1_10170 s b inst)

private theorem ec53842_526_1_10180 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_323 ec53842_526_1_175) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5090 ec53842_526_1_3534) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8725 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_323 ec53842_526_1_175) ec53842_526_1_183 ec53842_526_1_5090 ec53842_526_1_3534 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8718 s b inst) ec53842_526_1_323 ec53842_526_1_175 ec53842_526_1_3748 ec53842_526_1_3734 (ec53842_526_1_8722 s b inst ec53842_526_1_174 ec53842_526_1_3604 (nat_lit 3) (ec53842_526_1_8721 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst))) (ec53842_526_1_8721 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst))) (ec53842_526_1_9619 s b inst)

private theorem ec53842_526_1_10181 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5090 ec53842_526_1_3534) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10180 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec53842_526_1_10190 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 37401142543751129340168896383)) ec53842_526_1_5591) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5591 Bool.false (nat_lit 37401142543751129340168896383) (ec53842_526_1_10181 s b inst)

private theorem ec53842_526_1_10201 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5605 ec53842_526_1_5023) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5605 ec53842_526_1_5023 Bool.false Bool.false (ec53842_526_1_10190 s b inst)

private theorem ec53842_526_1_10213 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5254 ec53842_526_1_6068) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5254 ec53842_526_1_6068 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5216 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_6806 b inst) (ec53842_526_1_6874 b inst) ec53842_526_1_4406 ec53842_526_1_3337 (ec53842_526_1_8721 s b inst ec53842_526_1_2493 (ec53842_526_1_6806 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) (ec53842_526_1_6614 b inst)))) (ec53842_526_1_8724 s b inst ec53842_526_1_5585 ec53842_526_1_5488 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5570 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6480 s) (ec53842_526_1_6469 s) ec53842_526_1_4575 ec53842_526_1_4487 (ec53842_526_1_8721 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)) (ec53842_526_1_6437 s))) (ec53842_526_1_8726 s b inst ec53842_526_1_5460 Bool.false (nat_lit 830472191) (ec53842_526_1_8725 s b inst (ec53842_526_1_6657 s) (ec53842_526_1_6675 s) ec53842_526_1_4107 ec53842_526_1_4613 (ec53842_526_1_8722 s b inst (ec53842_526_1_6522 s) ec53842_526_1_4016 (nat_lit 10000) (ec53842_526_1_8721 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst)) (ec53842_526_1_6965 s))))

private theorem ec53842_526_1_10221 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5208 ec53842_526_1_4901) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_5208 ec53842_526_1_4901 Bool.true Bool.true (ec53842_526_1_8641 s B ec53842_526_1_5165 Bool.true (nat_lit 99) (ec53842_526_1_8639 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6712 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6479 s) ec53842_526_1_512) ec53842_526_1_2634 ec53842_526_1_4596 (ec53842_526_1_8645 s B (ec53842_526_1_6712 s) ec53842_526_1_2462 (nat_lit 65536) (ec53842_526_1_8637 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B))) (ec53842_526_1_8644 s B (ec53842_526_1_6479 s) ec53842_526_1_512 ec53842_526_1_3589 ec53842_526_1_2303 (ec53842_526_1_9066 s B) (ec53842_526_1_9532 s B)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6479 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1))) (ec53842_526_1_8647 s B ec53842_526_1_2574 ec53842_526_1_4138 Bool.true Bool.true (ec53842_526_1_8641 s B ec53842_526_1_2326 Bool.true (nat_lit 79228162514264337524824368742329) (ec53842_526_1_8639 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8633 s B)) (ec53842_526_1_9528 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8639 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2754 ec53842_526_1_2364 (ec53842_526_1_8645 s B ec53842_526_1_1638 ec53842_526_1_2679 (nat_lit 100) (ec53842_526_1_8637 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B))) (ec53842_526_1_8651 s B (nat_lit 70) (ec53842_526_1_9528 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))

private theorem ec53842_526_1_10227 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_5949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5856 ec53842_526_1_5949) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_5856 ec53842_526_1_5949 Bool.true Bool.false (ec53842_526_1_10221 s B)

private theorem ec53842_526_1_10232 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5127 ec53842_526_1_3433) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5127 ec53842_526_1_3433 Bool.false Bool.true (ec53842_526_1_8726 s b inst ec53842_526_1_5101 Bool.false (nat_lit 127) (ec53842_526_1_8730 s b inst (ec53842_526_1_6691 b inst) (ec53842_526_1_6522 s) ec53842_526_1_3418 ec53842_526_1_4057 (ec53842_526_1_8721 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)) (ec53842_526_1_9561 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) (ec53842_526_1_6656 s b inst hb) (ec53842_526_1_7604 b inst inst_1)))) (ec53842_526_1_8726 s b inst ec53842_526_1_3308 Bool.true (nat_lit 285767534043495568916428618797) (ec53842_526_1_8733 s b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8718 s b inst)) (ec53842_526_1_9651 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec53842_526_1_10238 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6142 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5594 ec53842_526_1_6142) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5594 ec53842_526_1_6142 Bool.true Bool.true (ec53842_526_1_10232 s b inst inst_1 hb)

private theorem ec53842_526_1_10245 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6874 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6691 b inst) ec53842_526_1_183) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3336 ec53842_526_1_4897) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8729 s b inst (ec53842_526_1_6874 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6691 b inst) ec53842_526_1_183) ec53842_526_1_3336 ec53842_526_1_4897 (ec53842_526_1_8721 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)) (ec53842_526_1_8734 s b inst (ec53842_526_1_6691 b inst) ec53842_526_1_183 ec53842_526_1_3424 ec53842_526_1_3534 (ec53842_526_1_8716 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)) (ec53842_526_1_9619 s b inst))

private theorem ec53842_526_1_10247 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3336 ec53842_526_1_4897) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_10245 s b inst ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53842_526_1_6646 b inst) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (ec53842_526_1_7075 b inst) (@Eq.refl Bool Bool.true)).1 (ec53842_526_1_7604 b inst inst_1))

private theorem ec53842_526_1_10252 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 127)) ec53842_526_1_5441) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5441 Bool.false (nat_lit 127) (ec53842_526_1_10247 s b inst inst_1)

private theorem ec53842_526_1_10261 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5347 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5478 ec53842_526_1_5347) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5478 ec53842_526_1_5347 Bool.false Bool.true (ec53842_526_1_10252 s b inst inst_1)

private theorem ec53842_526_1_10283 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_4472 ec53842_526_1_5937) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_4472 ec53842_526_1_5937 Bool.false Bool.true (ec53842_526_1_8641 s B ec53842_526_1_4391 Bool.false (nat_lit 99) (ec53842_526_1_8642 s B (ec53842_526_1_6496 s) (ec53842_526_1_6775 s) ec53842_526_1_2830 ec53842_526_1_2703 (ec53842_526_1_8637 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)) (ec53842_526_1_8638 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)) (ec53842_526_1_6619 s))) (ec53842_526_1_9957 s genericMarker B hB)

private theorem ec53842_526_1_10296 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_6120 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_6085 ec53842_526_1_6120) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_6085 ec53842_526_1_6120 Bool.true Bool.true (ec53842_526_1_10283 s genericMarker B hB)

private theorem ec53842_526_1_10301 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4847 ec53842_526_1_5433) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9828 s b inst (ec53842_526_1_8726 s b inst ec53842_526_1_5399 Bool.false (nat_lit 127) (ec53842_526_1_8725 s b inst (ec53842_526_1_6949 s) (ec53842_526_1_6931 s) ec53842_526_1_4346 ec53842_526_1_4193 (ec53842_526_1_8722 s b inst (ec53842_526_1_6794 s) ec53842_526_1_4280 (nat_lit 100) (ec53842_526_1_8721 s b inst ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst) (ec53842_526_1_9482 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)) (ec53842_526_1_7137 s)))

private theorem ec53842_526_1_10404 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5132 ec53842_526_1_5157) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5132 ec53842_526_1_5157 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5092 Bool.false (nat_lit 292196426123055697970069502) (ec53842_526_1_8730 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53842_526_1_169) ec53842_526_1_3567 ec53842_526_1_3940 (ec53842_526_1_8722 s b inst ec53842_526_1_1696 ec53842_526_1_3472 (nat_lit 594) (ec53842_526_1_9628 s b inst)) (ec53842_526_1_8723 s b inst ec53842_526_1_169 ec53842_526_1_3856 (nat_lit 256) (ec53842_526_1_8716 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (ec53842_526_1_8726 s b inst ec53842_526_1_5111 Bool.false (nat_lit 35668509048224572506111) (ec53842_526_1_8730 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_183) ec53842_526_1_1329 ec53842_526_1_3668 ec53842_526_1_3923 (ec53842_526_1_8722 s b inst ec53842_526_1_183 ec53842_526_1_3557 (nat_lit 1048576) (ec53842_526_1_8721 s b inst ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst) (ec53842_526_1_9610 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)) (ec53842_526_1_1435 ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_1329 ec53842_526_1_539 ec53842_526_1_342 ec53842_526_1_1362)).1))

private theorem ec53842_526_1_10519 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5732 ec53842_526_1_6062) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9861 s B (ec53842_526_1_9837 s B)

private theorem ec53842_526_1_10530 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) ec53842_526_1_6277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_6223 ec53842_526_1_6277) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_6223 ec53842_526_1_6277 Bool.true Bool.true (ec53842_526_1_10519 s B)

private theorem ec53842_526_1_10582 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5314 ec53842_526_1_5918) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5314 ec53842_526_1_5918 Bool.true Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5278 Bool.true (nat_lit 35668509048224572506111) (ec53842_526_1_8733 s b inst ec53842_526_1_1329 (ec53842_526_1_6866 s) ec53842_526_1_3928 ec53842_526_1_4162 (ec53842_526_1_8721 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst)) (ec53842_526_1_1396 (nat_lit 0) (ec53842_526_1_6866 s) (ec53842_526_1_1393 (nat_lit 0) (ec53842_526_1_6647 s) (ec53842_526_1_7525 s genericMarker))))) (ec53842_526_1_10301 s b inst)

private theorem ec53842_526_1_10590 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5605 ec53842_526_1_5023) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10201 s b inst (ec53842_526_1_8726 s b inst ec53842_526_1_4969 Bool.false (nat_lit 112203427631253388020506689151) (ec53842_526_1_8725 s b inst ec53842_526_1_1696 ec53842_526_1_174 ec53842_526_1_3472 ec53842_526_1_3598 (ec53842_526_1_9628 s b inst) (ec53842_526_1_8716 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

private theorem ec53842_526_1_10601 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6007 ec53842_526_1_6115) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6007 ec53842_526_1_6115 Bool.false Bool.false (ec53842_526_1_10590 s b inst)

private theorem ec53842_526_1_10636 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5684 ec53842_526_1_5704) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10131 s genericMarker b inst (ec53842_526_1_10039 s genericMarker b inst)

private theorem ec53842_526_1_10643 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5856 ec53842_526_1_5949) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10227 s B (ec53842_526_1_9886 s B)

private theorem ec53842_526_1_10652 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_6281 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_6205 ec53842_526_1_6281) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_6205 ec53842_526_1_6281 Bool.true Bool.true (ec53842_526_1_10643 s B)

private theorem ec53842_526_1_10673 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5176 ec53842_526_1_5896) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5176 ec53842_526_1_5896 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5134 Bool.false (nat_lit 37401142543751129340168896383) (ec53842_526_1_8725 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_526_1_169) ec53842_526_1_175 ec53842_526_1_3883 ec53842_526_1_3715 (ec53842_526_1_8722 s b inst ec53842_526_1_169 ec53842_526_1_3816 (nat_lit 2) (ec53842_526_1_8721 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec53842_526_1_10404 s b inst)

private theorem ec53842_526_1_10682 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6195 ec53842_526_1_6189) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10179 s b inst (ec53842_526_1_10213 s b inst)

private theorem ec53842_526_1_10744 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5827 ec53842_526_1_6137) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5827 ec53842_526_1_6137 Bool.true Bool.true (ec53842_526_1_8726 s b inst ec53842_526_1_5820 Bool.true (nat_lit 12671) (ec53842_526_1_8733 s b inst (ec53842_526_1_6830 s) (ec53842_526_1_6705 s) ec53842_526_1_4663 ec53842_526_1_5282 (ec53842_526_1_8722 s b inst (ec53842_526_1_6675 s) ec53842_526_1_4608 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6480 s) ec53842_526_1_512 ec53842_526_1_4570 ec53842_526_1_3334 (ec53842_526_1_8716 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)) (ec53842_526_1_9660 s b inst)) (ec53842_526_1_7179 s))) (ec53842_526_1_10636 s genericMarker b inst)

private theorem ec53842_526_1_10748 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6228 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6257 ec53842_526_1_6228) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6257 ec53842_526_1_6228 Bool.true Bool.true (ec53842_526_1_10744 s genericMarker b inst)

private theorem ec53842_526_1_10806 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5594 ec53842_526_1_6142) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10238 s b inst inst_1 hb (ec53842_526_1_10582 s genericMarker b inst)

private theorem ec53842_526_1_10808 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6245 ec53842_526_1_6315) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6245 ec53842_526_1_6315 Bool.true Bool.false (ec53842_526_1_10806 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_10897 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6007 ec53842_526_1_6115) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10601 s b inst (ec53842_526_1_10673 s b inst)

private theorem ec53842_526_1_10898 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6337 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6270 ec53842_526_1_6337) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6270 ec53842_526_1_6337 Bool.false Bool.true (ec53842_526_1_10897 s b inst)

private theorem ec53842_526_1_10946 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8641 s B

private theorem ec53842_526_1_10948 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_9256 s genericMarker

private theorem ec53842_526_1_10949 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B

private theorem ec53842_526_1_10950 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8645 s B

private theorem ec53842_526_1_10951 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7456 s B

private theorem ec53842_526_1_10952 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8638 s B

private theorem ec53842_526_1_10954 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8637 s B

private theorem ec53842_526_1_10955 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1626 (ec53842_526_1_8393 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9246 s B

private theorem ec53842_526_1_10956 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8644 s B

private theorem ec53842_526_1_10958 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (Nat.add ec53842_526_1_5190 ec53842_526_1_5817) (ec53842_526_1_7758 s ec53842_526_1_5190 ec53842_526_1_5817 Bool.true Bool.true (ec53842_526_1_7758 s ec53842_526_1_4002 ec53842_526_1_3785 Bool.false Bool.true (ec53842_526_1_7767 s ec53842_526_1_3915 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7743 s) (ec53842_526_1_6633 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6712 s) ec53842_526_1_1796) ec53842_526_1_1668 ec53842_526_1_2881 (ec53842_526_1_7740 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)) (ec53842_526_1_7763 s (ec53842_526_1_6712 s) ec53842_526_1_1796 ec53842_526_1_1541 ec53842_526_1_1551 (ec53842_526_1_7735 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)) (ec53842_526_1_7774 s ec53842_526_1_1638 ec53842_526_1_1381 (nat_lit 1) (ec53842_526_1_7735 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s)))) (ec53842_526_1_316 (ec53842_526_1_6496 s) (ec53842_526_1_6479 s) ((ec53842_526_1_6897 s).1 (ec53842_526_1_7362 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (Nat.add ec53842_526_1_6205 ec53842_526_1_6281) (ec53842_526_1_6496 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6479 s)) (ec53842_526_1_2156 ec53842_526_1_984) (Nat.mul (nat_lit 2) ec53842_526_1_3541) (ec53842_526_1_10952 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)) (ec53842_526_1_10950 s B (ec53842_526_1_6479 s) ec53842_526_1_3541 (nat_lit 2) (ec53842_526_1_10954 s B ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B) (ec53842_526_1_8636 s B))) (nat_lit 99) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10652 s B (ec53842_526_1_10296 s genericMarker B hB (ec53842_526_1_10949 s B ec53842_526_1_5449 ec53842_526_1_5796 Bool.false Bool.true (ec53842_526_1_10946 s B ec53842_526_1_5418 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_10945 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6791 s) (ec53842_526_1_10947 s B)) ec53842_526_1_3313 ec53842_526_1_4865 (ec53842_526_1_10954 s B ec53842_526_1_1593 (ec53842_526_1_10945 s B) (ec53842_526_1_10957 s B) (ec53842_526_1_10955 s B)) (ec53842_526_1_10956 s B (ec53842_526_1_6791 s) (ec53842_526_1_10947 s B) ec53842_526_1_3419 ec53842_526_1_3458 (ec53842_526_1_10952 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)) (ec53842_526_1_10952 s B ec53842_526_1_1807 (ec53842_526_1_10947 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B))) ((ec53842_526_1_10951 s B).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_10951 s B).1 (ec53842_526_1_6566 s).1 (ec53842_526_1_7892 s B hB))))) (ec53842_526_1_10949 s B ec53842_526_1_4411 ec53842_526_1_5315 Bool.true Bool.false (ec53842_526_1_10946 s B ec53842_526_1_4311 Bool.true (nat_lit 4294967295999) (ec53842_526_1_8639 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2312 ec53842_526_1_3089 (ec53842_526_1_10950 s B ec53842_526_1_335 ec53842_526_1_2196 (nat_lit 18446744073709551616) (ec53842_526_1_10954 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350391355958890400)) (ec53842_526_1_9520 s B))) (ec53842_526_1_10952 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B)) (ec53842_526_1_10948 s genericMarker))) (ec53842_526_1_10946 s B ec53842_526_1_5272 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8633 s B) (ec53842_526_1_10953 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_10945 s B) ec53842_526_1_1796) ec53842_526_1_3234 ec53842_526_1_4622 (ec53842_526_1_10954 s B ec53842_526_1_1501 (ec53842_526_1_10953 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)) (ec53842_526_1_10956 s B (ec53842_526_1_10945 s B) ec53842_526_1_1796 ec53842_526_1_3283 ec53842_526_1_2787 (ec53842_526_1_10952 s B ec53842_526_1_1593 (ec53842_526_1_10945 s B) (ec53842_526_1_10957 s B) (ec53842_526_1_10955 s B)) (ec53842_526_1_8643 s B ec53842_526_1_1638 ec53842_526_1_2588 (nat_lit 1) (ec53842_526_1_10952 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B)))) (ec53842_526_1_316 (ec53842_526_1_6750 s B) (ec53842_526_1_7401 s B) (ec53842_526_1_7370 s B hB) h))))))))))) (ec53842_526_1_7758 s ec53842_526_1_1613 ec53842_526_1_2788 Bool.true Bool.true (ec53842_526_1_7767 s ec53842_526_1_1472 Bool.true (nat_lit 9671406556917033389260799929) (ec53842_526_1_7764 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7743 s)) (ec53842_526_1_9049 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_7764 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1579 ec53842_526_1_1378 (ec53842_526_1_7756 s ec53842_526_1_1638 ec53842_526_1_1385 (nat_lit 100) (ec53842_526_1_7740 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s))) (ec53842_526_1_7800 s (nat_lit 70) (ec53842_526_1_9049 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))) (ec53842_526_1_7758 s ec53842_526_1_4833 ec53842_526_1_5145 Bool.false Bool.true (ec53842_526_1_7758 s ec53842_526_1_3362 ec53842_526_1_3435 Bool.false Bool.false (ec53842_526_1_7767 s ec53842_526_1_3185 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_7743 s) (ec53842_526_1_6712 s) (ec53842_526_1_6673 s) ec53842_526_1_1558 ec53842_526_1_1890 (ec53842_526_1_7740 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)) (ec53842_526_1_7774 s (ec53842_526_1_6523 s) ec53842_526_1_1738 (nat_lit 10) (ec53842_526_1_8732 s)) (ec53842_526_1_6966 s))) (ec53842_526_1_7767 s ec53842_526_1_3279 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7743 s) (ec53842_526_1_6637 s) (ec53842_526_1_6633 s) ec53842_526_1_1882 ec53842_526_1_1632 (ec53842_526_1_7756 s (ec53842_526_1_6523 s) ec53842_526_1_1753 (nat_lit 90) (ec53842_526_1_7740 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s))) (ec53842_526_1_7735 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)) (ec53842_526_1_6964 s)))) (ec53842_526_1_7758 s ec53842_526_1_4246 ec53842_526_1_3274 Bool.true Bool.true (ec53842_526_1_7767 s ec53842_526_1_4148 Bool.true (nat_lit 7999) (ec53842_526_1_7764 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2123 ec53842_526_1_3030 (ec53842_526_1_7756 s (ec53842_526_1_6726 s) ec53842_526_1_1934 (nat_lit 65536) (ec53842_526_1_7740 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s))) (ec53842_526_1_7763 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1738 ec53842_526_1_1403 (ec53842_526_1_8732 s) (ec53842_526_1_7800 s (nat_lit 1048576) (ec53842_526_1_9049 s))) (ec53842_526_1_7727 s genericMarker))) (ec53842_526_1_7767 s ec53842_526_1_3097 Bool.true (nat_lit 524287999) (ec53842_526_1_7764 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1408 ec53842_526_1_1957 (ec53842_526_1_7756 s ec53842_526_1_335 ec53842_526_1_1343 (nat_lit 18446744073709551616) (ec53842_526_1_7740 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200)) (ec53842_526_1_9025 s))) (ec53842_526_1_7735 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s)) (ec53842_526_1_10948 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10960 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → (@LT.lt Real Real.instLT (ec53842_526_1_7493 s B) (ec53842_526_1_6750 s B) → False) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_s841 (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B) (ec53842_526_1_10958 s genericMarker B hB)

private theorem ec53842_526_1_10969 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6245 ec53842_526_1_6315) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10808 s genericMarker b inst inst_1 hb (ec53842_526_1_10682 s b inst)

private theorem ec53842_526_1_10970 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6355 ec53842_526_1_6368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6355 ec53842_526_1_6368 Bool.true Bool.true (ec53842_526_1_10969 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_11019 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8061 s B

private theorem ec53842_526_1_11020 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_9256 s genericMarker

private theorem ec53842_526_1_11021 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B

private theorem ec53842_526_1_11023 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (ec53842_526_1_7557 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8770 s B

private theorem ec53842_526_1_11025 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_455 (ec53842_526_1_7702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8771 s B

private theorem ec53842_526_1_11026 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8054 s B

private theorem ec53842_526_1_11027 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7362 s genericMarker

private theorem ec53842_526_1_11029 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8604 s B

private theorem ec53842_526_1_11031 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8056 s B

private theorem ec53842_526_1_11032 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8602 s B

private theorem ec53842_526_1_11034 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8608 s B

private theorem ec53842_526_1_11035 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8066 s B

private theorem ec53842_526_1_11037 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_203 (ec53842_526_1_7606 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8990 s B

private theorem ec53842_526_1_11039 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_839 (ec53842_526_1_7912 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9446 s B

private theorem ec53842_526_1_11042 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1801 (ec53842_526_1_8527 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9149 s B

private theorem ec53842_526_1_11043 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8074 s B

private theorem ec53842_526_1_11044 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_110 (ec53842_526_1_7511 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9058 s B

private theorem ec53842_526_1_11045 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8607 s B

private theorem ec53842_526_1_11047 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8597 s B

private theorem ec53842_526_1_11050 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8593 s B

private theorem ec53842_526_1_11051 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_7370 s B hB

private theorem ec53842_526_1_11052 :
    ∀ (s : Nat) (B : Real), Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11049 s B) (ec53842_526_1_11048 s B) :=
  fun (s : Nat) (B : Real) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_526_1_11048 s B) (ec53842_526_1_11049 s B) h

private theorem ec53842_526_1_11053 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_11027 s genericMarker

private theorem ec53842_526_1_11057 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11026 s B

private theorem ec53842_526_1_11059 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_203 (ec53842_526_1_7606 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11037 s B

private theorem ec53842_526_1_11060 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11019 s B

private theorem ec53842_526_1_11061 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11021 s B

private theorem ec53842_526_1_11062 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1801 (ec53842_526_1_8527 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11042 s B

private theorem ec53842_526_1_11063 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_839 (ec53842_526_1_7912 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11039 s B

private theorem ec53842_526_1_11064 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_455 (ec53842_526_1_7702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11025 s B

private theorem ec53842_526_1_11065 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11050 s B

private theorem ec53842_526_1_11066 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11029 s B

private theorem ec53842_526_1_11067 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (ec53842_526_1_7557 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11023 s B

private theorem ec53842_526_1_11068 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11034 s B

private theorem ec53842_526_1_11070 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_110 (ec53842_526_1_7511 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11044 s B

private theorem ec53842_526_1_11073 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11035 s B

private theorem ec53842_526_1_11074 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11031 s B

private theorem ec53842_526_1_11075 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_11020 s genericMarker

private theorem ec53842_526_1_11079 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11032 s B

private theorem ec53842_526_1_11081 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11043 s B

private theorem ec53842_526_1_11082 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11045 s B

private theorem ec53842_526_1_11083 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11047 s B

private theorem ec53842_526_1_11084 :
    ∀ (s : Nat) (B : Real), Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11049 s B) (ec53842_526_1_11048 s B) :=
  fun (s : Nat) (B : Real) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ ec53842_526_1_11052 s B h

private theorem ec53842_526_1_11085 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_11051 s B hB

private theorem ec53842_526_1_11086 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ ec53842_526_1_10960 s genericMarker B hB fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_526_1_11022 s B) (ec53842_526_1_11049 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (Nat.add ec53842_526_1_5758 ec53842_526_1_6129) (ec53842_526_1_7900 s ec53842_526_1_5758 ec53842_526_1_6129 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_4603 ec53842_526_1_5120 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_3873 ec53842_526_1_1832 Bool.true Bool.true (ec53842_526_1_7888 s ec53842_526_1_3720 Bool.true (nat_lit 24) (ec53842_526_1_7896 s ec53842_526_1_3673 (ec53842_526_1_6523 s) ec53842_526_1_2037 ec53842_526_1_2170 (ec53842_526_1_7869 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)) (ec53842_526_1_8968 s) (ec53842_526_1_7391 s genericMarker))) (ec53842_526_1_7888 s ec53842_526_1_1684 Bool.true (nat_lit 950706258875943199072518024050769919) (ec53842_526_1_7896 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7879 s)) (ec53842_526_1_9139 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_526_1_7900 s ec53842_526_1_3359 ec53842_526_1_4121 Bool.true Bool.false (ec53842_526_1_7888 s ec53842_526_1_3210 Bool.true (nat_lit 262143) (ec53842_526_1_7896 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1817 ec53842_526_1_1623 (ec53842_526_1_7889 s ec53842_526_1_1638 ec53842_526_1_1660 (nat_lit 100) (ec53842_526_1_7869 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s))) (ec53842_526_1_7918 s (nat_lit 70) (ec53842_526_1_9139 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_526_1_7888 s ec53842_526_1_4025 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7879 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2371 ec53842_526_1_2458 (ec53842_526_1_7889 s (ec53842_526_1_6523 s) ec53842_526_1_2230 (nat_lit 30000) (ec53842_526_1_7869 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s))) (ec53842_526_1_7875 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)) (ec53842_526_1_6959 s))))) (ec53842_526_1_7900 s ec53842_526_1_5409 ec53842_526_1_5834 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_3798 ec53842_526_1_4683 Bool.false Bool.true (ec53842_526_1_7888 s ec53842_526_1_3618 Bool.false (nat_lit 24) (ec53842_526_1_7904 s ec53842_526_1_1905 ec53842_526_1_3673 ec53842_526_1_2024 ec53842_526_1_2073 (ec53842_526_1_7889 s ec53842_526_1_1804 ec53842_526_1_1925 (nat_lit 1048576) (ec53842_526_1_7869 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s))) (ec53842_526_1_7875 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)) ec53842_526_1_6110)) (ec53842_526_1_7888 s ec53842_526_1_4600 Bool.true (nat_lit 786405785574) (ec53842_526_1_7896 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2497 ec53842_526_1_3440 (ec53842_526_1_7889 s (ec53842_526_1_6726 s) ec53842_526_1_2393 (nat_lit 65536) (ec53842_526_1_7869 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s))) (ec53842_526_1_7937 s ec53842_526_1_512 ec53842_526_1_2170 ec53842_526_1_1629 (ec53842_526_1_8968 s) (ec53842_526_1_7918 s (nat_lit 1048576) (ec53842_526_1_9139 s))) (ec53842_526_1_7727 s genericMarker)))) (ec53842_526_1_7900 s ec53842_526_1_4540 ec53842_526_1_5365 Bool.false Bool.true (ec53842_526_1_7888 s ec53842_526_1_4436 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_7879 s) (ec53842_526_1_6723 s) (ec53842_526_1_6631 s) ec53842_526_1_1765 ec53842_526_1_3607 (ec53842_526_1_7869 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)) (ec53842_526_1_7937 s ec53842_526_1_1804 ec53842_526_1_2170 ec53842_526_1_1892 (ec53842_526_1_8968 s) (ec53842_526_1_7875 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s))) (ec53842_526_1_7028 s (ec53842_526_1_6624 s (ec53842_526_1_11053 s genericMarker) ec53842_526_1_6342)))) (ec53842_526_1_7900 s ec53842_526_1_3675 ec53842_526_1_4583 Bool.true Bool.false (ec53842_526_1_7888 s ec53842_526_1_3584 Bool.true (nat_lit 51537889563443199) (ec53842_526_1_7896 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1622 ec53842_526_1_2368 (ec53842_526_1_7889 s ec53842_526_1_335 ec53842_526_1_1528 (nat_lit 18446744073709551616) (ec53842_526_1_7869 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100)) (ec53842_526_1_9127 s))) (ec53842_526_1_7875 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s)) (ec53842_526_1_11075 s genericMarker))) (ec53842_526_1_7888 s ec53842_526_1_4502 Bool.false (nat_lit 26214399) (ec53842_526_1_7904 s (ec53842_526_1_6650 s) (ec53842_526_1_6887 s) ec53842_526_1_2457 ec53842_526_1_3305 (ec53842_526_1_7869 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)) (ec53842_526_1_7884 s (ec53842_526_1_6723 s) ec53842_526_1_1796 ec53842_526_1_1725 ec53842_526_1_1772 (ec53842_526_1_7875 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)) (ec53842_526_1_7902 s ec53842_526_1_1638 ec53842_526_1_1642 (nat_lit 1) (ec53842_526_1_7875 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s)))) (ec53842_526_1_6604 s (ec53842_526_1_6500 s) (ec53842_526_1_6941 s (ec53842_526_1_11053 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (Nat.add ec53842_526_1_6223 ec53842_526_1_6277) (ec53842_526_1_6502 s) (ec53842_526_1_6663 s) ec53842_526_1_3339 (Nat.mul (nat_lit 2) ec53842_526_1_2383) (ec53842_526_1_9284 s B) (ec53842_526_1_11066 s B (ec53842_526_1_6500 s) ec53842_526_1_2383 (nat_lit 2) (ec53842_526_1_11083 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B))) (nat_lit 49) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10530 s B (ec53842_526_1_11061 s B ec53842_526_1_6075 ec53842_526_1_6107 Bool.true Bool.true (ec53842_526_1_11061 s B ec53842_526_1_4539 ec53842_526_1_5910 Bool.true Bool.true (ec53842_526_1_11068 s B ec53842_526_1_4467 Bool.true (nat_lit 99) (ec53842_526_1_11079 s B (ec53842_526_1_11055 s B) (ec53842_526_1_11071 s B) ec53842_526_1_2982 ec53842_526_1_2704 (ec53842_526_1_11083 s B ec53842_526_1_1192 (ec53842_526_1_11055 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)) (ec53842_526_1_11065 s B ec53842_526_1_733 (ec53842_526_1_11071 s B) (ec53842_526_1_7423 s) (ec53842_526_1_11063 s B)) (ec53842_526_1_6928 s B (ec53842_526_1_11072 s B) (ec53842_526_1_11084 s B h) (ec53842_526_1_11085 s B hB)))) (ec53842_526_1_9980 s genericMarker B hB)) (ec53842_526_1_11061 s B ec53842_526_1_5435 ec53842_526_1_5751 Bool.false Bool.true (ec53842_526_1_11068 s B ec53842_526_1_5406 Bool.false (nat_lit 99) (ec53842_526_1_8605 s B (ec53842_526_1_11080 s B) (ec53842_526_1_6840 s B) ec53842_526_1_3378 ec53842_526_1_4820 (ec53842_526_1_11083 s B ec53842_526_1_1647 (ec53842_526_1_11080 s B) (ec53842_526_1_11069 s B) (ec53842_526_1_11062 s B)) (ec53842_526_1_11082 s B (ec53842_526_1_6510 s) (ec53842_526_1_6445 B) ec53842_526_1_3459 ec53842_526_1_3182 (ec53842_526_1_11065 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)) (ec53842_526_1_11065 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B))) (ec53842_526_1_7598 s B hB))) (ec53842_526_1_11061 s B ec53842_526_1_4302 ec53842_526_1_5236 Bool.true Bool.false (ec53842_526_1_11068 s B ec53842_526_1_4194 Bool.true (nat_lit 6442450943999999) (ec53842_526_1_11079 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2403 ec53842_526_1_2908 (ec53842_526_1_11066 s B ec53842_526_1_335 ec53842_526_1_2239 (nat_lit 18446744073709551616) (ec53842_526_1_11083 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475368975085586025587033899021110800)) (ec53842_526_1_9507 s B))) (ec53842_526_1_11065 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B)) (ec53842_526_1_11075 s genericMarker))) (ec53842_526_1_11068 s B ec53842_526_1_5195 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8596 s B) (ec53842_526_1_11071 s B) (ec53842_526_1_6784 s B ec53842_526_1_1796) ec53842_526_1_2792 ec53842_526_1_4598 (ec53842_526_1_11083 s B ec53842_526_1_733 (ec53842_526_1_11071 s B) (ec53842_526_1_7423 s) (ec53842_526_1_11063 s B)) (ec53842_526_1_11082 s B (ec53842_526_1_11080 s B) ec53842_526_1_1796 ec53842_526_1_3386 ec53842_526_1_2683 (ec53842_526_1_11065 s B ec53842_526_1_1647 (ec53842_526_1_11080 s B) (ec53842_526_1_11069 s B) (ec53842_526_1_11062 s B)) (ec53842_526_1_8599 s B ec53842_526_1_1638 ec53842_526_1_2544 (nat_lit 1) (ec53842_526_1_11065 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B)))) (ec53842_526_1_316 (ec53842_526_1_11072 s B) (ec53842_526_1_11076 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11056 s B) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11056 s B) (ec53842_526_1_11085 s B hB)) (ec53842_526_1_11084 s B h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (Nat.add ec53842_526_1_2512 ec53842_526_1_4354) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_11076 s B)) ec53842_526_1_1405 (Nat.mul (nat_lit 2) ec53842_526_1_1124) (ec53842_526_1_11067 s B) (ec53842_526_1_11073 s B (ec53842_526_1_11076 s B) ec53842_526_1_1124 (nat_lit 2) (ec53842_526_1_11074 s B ec53842_526_1_110 (ec53842_526_1_11076 s B) (ec53842_526_1_11058 s B) (ec53842_526_1_11059 s B))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_11081 s B ec53842_526_1_2512 ec53842_526_1_4354 Bool.true Bool.true (ec53842_526_1_11060 s B (ec53842_526_1_11056 s B) (ec53842_526_1_11072 s B) ec53842_526_1_1350 ec53842_526_1_1405 (ec53842_526_1_11074 s B ec53842_526_1_203 (ec53842_526_1_11056 s B) (ec53842_526_1_11054 s B) (ec53842_526_1_11064 s B)) (ec53842_526_1_11067 s B) (ec53842_526_1_11084 s B h)) (ec53842_526_1_11081 s B ec53842_526_1_3271 ec53842_526_1_2229 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_11078 s B) ec53842_526_1_3109 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_11078 s B) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B)) ec53842_526_1_1421 ec53842_526_1_1973 (ec53842_526_1_11074 s B ec53842_526_1_455 (ec53842_526_1_11072 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_11078 s B) (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B) ec53842_526_1_885 ec53842_526_1_1106 (ec53842_526_1_11057 s B (nat_lit 1) (ec53842_526_1_11077 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_11070 s B)) (ec53842_526_1_11057 s B ec53842_526_1_110 (ec53842_526_1_11076 s B) (ec53842_526_1_11058 s B) (ec53842_526_1_11059 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B)))) (ec53842_526_1_11060 s B (ec53842_526_1_11022 s B) (ec53842_526_1_11056 s B) ec53842_526_1_1138 ec53842_526_1_1283 (ec53842_526_1_11073 s B (ec53842_526_1_11077 s B) ec53842_526_1_971 (nat_lit 2) (ec53842_526_1_11074 s B (nat_lit 1) (ec53842_526_1_11077 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_11070 s B))) (ec53842_526_1_11057 s B ec53842_526_1_203 (ec53842_526_1_11056 s B) (ec53842_526_1_11054 s B) (ec53842_526_1_11064 s B)) h_1))))))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11087 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7566 s B (ec53842_526_1_6750 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) (ec53842_526_1_11086 s genericMarker B hB)

private theorem ec53842_526_1_11088 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B)) (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) (@id (@Eq Prop (ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B)) (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) (@ec53842_526_1_117 (ec53842_526_1_7163 s p B) (ec53842_526_1_7566 s B) (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) (@ec53842_526_1_178 (ec53842_526_1_7107 s p B) (ec53842_526_1_7557 s B) ec53842_526_1_16 (@ec53842_526_1_29 (ec53842_526_1_6953 s p B) (ec53842_526_1_7461 s B) (@ec53842_526_1_170 (ec53842_526_1_6873 s p B) (ec53842_526_1_7401 s B) ec53842_526_1_383 (@ec53842_526_1_91 (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) (ec53842_526_1_6653 s) (ec53842_526_1_8263 s B))) (ec53842_526_1_6486 s B))) (ec53842_526_1_7503 s B))) (ec53842_526_1_11087 s genericMarker B hB)

private theorem ec53842_526_1_11102 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst

private theorem ec53842_526_1_11104 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst

private theorem ec53842_526_1_11108 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8721 s b inst

private theorem ec53842_526_1_11109 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) → @LT.lt Real Real.instLT (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (h : Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_526_1_11103 s b inst) (ec53842_526_1_6763 s) h

private theorem ec53842_526_1_11110 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) (h : Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (Nat.add ec53842_526_1_6355 ec53842_526_1_6368) (ec53842_526_1_10970 s genericMarker b inst inst_1 hb (ec53842_526_1_10898 s b inst (ec53842_526_1_10748 s genericMarker b inst (ec53842_526_1_8724 s b inst ec53842_526_1_5863 ec53842_526_1_6025 Bool.false Bool.true (ec53842_526_1_11104 s b inst ec53842_526_1_5846 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_11105 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11101 b inst) (ec53842_526_1_6794 s)) ec53842_526_1_4322 ec53842_526_1_5444 (ec53842_526_1_11108 s b inst ec53842_526_1_2414 (ec53842_526_1_11105 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)) (ec53842_526_1_8734 s b inst (ec53842_526_1_11101 b inst) (ec53842_526_1_6794 s) ec53842_526_1_4379 ec53842_526_1_4285 (ec53842_526_1_11102 s b inst ec53842_526_1_2493 (ec53842_526_1_11101 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)) (ec53842_526_1_9509 s b inst)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_526_1_6569 b inst) (ec53842_526_1_6602 s)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11103 s b inst) (ec53842_526_1_11107 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_526_1_6602 s) ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 50))).1 (ec53842_526_1_11109 s b inst h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_526_1_11103 s b inst) (ec53842_526_1_11107 s b inst) (ec53842_526_1_6938 s b inst)))))) (ec53842_526_1_10261 s b inst inst_1 (ec53842_526_1_11104 s b inst ec53842_526_1_5317 Bool.true (nat_lit 127) (ec53842_526_1_8733 s b inst (ec53842_526_1_6931 s) (ec53842_526_1_11106 s b inst) ec53842_526_1_4233 ec53842_526_1_3961 (ec53842_526_1_11108 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)) (ec53842_526_1_11102 s b inst ec53842_526_1_1534 (ec53842_526_1_11106 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) (ec53842_526_1_11109 s b inst h) ((ec53842_526_1_7078 s).1 (ec53842_526_1_7658 s)))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11111 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Classical.byContradiction (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) (ec53842_526_1_11110 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_11112 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Eq.mpr (ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s)) (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) (@id (@Eq Prop (ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s)) (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) (@ec53842_526_1_117 (ec53842_526_1_6950 s p B b inst) (ec53842_526_1_7037 s b inst) (ec53842_526_1_6558 s) (ec53842_526_1_6763 s) (@ec53842_526_1_178 (ec53842_526_1_6882 s p B b inst) (ec53842_526_1_6981 s b inst) ec53842_526_1_16 (ec53842_526_1_7699 s p B b inst)) (ec53842_526_1_7672 s))) (ec53842_526_1_11111 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_11416 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7358 s p B b inst (ec53842_526_1_6471 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Eq.mpr (ec53842_526_1_7358 s p B b inst (ec53842_526_1_6471 s)) (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s)) (@id (@Eq Prop (ec53842_526_1_7358 s p B b inst (ec53842_526_1_6471 s)) (ec53842_526_1_7641 s p b inst (ec53842_526_1_6632 s))) (@ec53842_526_1_117 (ec53842_526_1_7358 s p B b inst) (ec53842_526_1_7641 s p b inst) (ec53842_526_1_6471 s) (ec53842_526_1_6632 s) (@ec53842_526_1_178 (ec53842_526_1_7312 s p B b inst) (ec53842_526_1_7625 s p b inst) ec53842_526_1_16 (@ec53842_526_1_104 (ec53842_526_1_7097 s p B b inst) (ec53842_526_1_7192 s b inst) (ec53842_526_1_6530 s p) (ec53842_526_1_7187 s p) (@ec53842_526_1_170 (ec53842_526_1_7068 s p B b inst) (ec53842_526_1_7159 s b inst) ec53842_526_1_634 (@ec53842_526_1_29 (ec53842_526_1_6920 s p B b inst) (ec53842_526_1_7046 s b inst) (@ec53842_526_1_170 (ec53842_526_1_6882 s p B b inst) (ec53842_526_1_6981 s b inst) ec53842_526_1_473 (ec53842_526_1_7699 s p B b inst)) (ec53842_526_1_2410 s))) (ec53842_526_1_8103 s p))) (@ec53842_526_1_91 (ec53842_526_1_6428 s) (ec53842_526_1_6600 s) Real.exp (ec53842_526_1_6765 s ec53842_526_1_2226 (OAI.NumberTheory.Transcendence.LoopD.ampFrame_def s))))) (ec53842_526_1_11415_s841 s genericMarker p b inst inst_1 hb)

private theorem ec53842_526_1_11425 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11424_s841 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11088 s genericMarker p B hB)

private theorem ec53842_526_1_11426 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11425 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11112 s genericMarker p B b inst inst_1 hb)

private theorem ec53842_526_1_11427 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) [inst : Fintype b] [Nonempty b], ec53842_526_1_45 (@Fintype.card b inst) s → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) [inst : Fintype b] [inst_1 : Nonempty b] (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11426 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11416 s genericMarker p B b inst inst_1 hb)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem WorldScales.assemblyStep : WorldScales := by
  unfold WorldScales
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec53842_526_1_64 (fun (s : Nat) ↦ ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) [inst : Fintype b] [Nonempty b], ec53842_526_1_45 (@Fintype.card b inst) s → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst) ec53842_526_1_6374 ec53842_526_1_11427)

end OAI.NumberTheory.Transcendence.LoopD
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_PadicLogarithms_Theorems
set_option linter.all false
set_option linter.unusedVariables false

/-! # Algebraic independence and regulators of p-adic logarithms -/

section

theorem OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled_s841_oai :
    OAI.NumberTheory.Transcendence.LoopD.WorldScales :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled_s841_oai
