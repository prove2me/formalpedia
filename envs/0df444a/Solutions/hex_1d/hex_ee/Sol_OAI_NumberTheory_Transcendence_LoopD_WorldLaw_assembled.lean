-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:51.826651+00:00
-- url     : https://prove2.me/submissions/a4ec1dc6-9b34-4886-b46f-074e12f62c29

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
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
import Theorems.hex_a4.hex_42.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_costSpecs
import Theorems.hex_43.hex_7b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeLeft
import Theorems.hex_e1.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeRight
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_d3.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideHead
import Theorems.hex_b1.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideTail
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_65.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLt
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_0c.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_reflex
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_44.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_42.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_c9.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_b2.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_02.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowTwo
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
import Theorems.hex_1b.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard
import Theorems.hex_89.hex_c5.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11416
import Theorems.hex_cf.hex_83.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11423
import Theorems.hex_f8.hex_9b.Thm_OAI_NumberTheory_Transcendence_Mobile_MobilePrinciple_assembled
import Theorems.hex_b7.hex_cb.Thm_OAI_NumberTheory_Transcendence_Shared_GenericPoint_Internal_here

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

attribute [local instance] primes_fact

section
variable (p : Option Nat.Primes)

lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

end

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl

@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

namespace Stage

variable {K}

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩

lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩

lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le

lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ ite_eq_right hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]

lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ ite_eq_right h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp

lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

section

variable {f g : (K →+* closureAt p) → ℝ}

lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))

@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1

end

variable {f g : Emb K → ℝ}

lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum

lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1

lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)

lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))

lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]

@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ ite_eq_right h)]
  exact localMean_const c

/-! Linearity lemmas in lambda style -/

lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Degree
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ : Type*}

section

variable {α β γ : Type*} {x : ι → α}

lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _

lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn

lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _

end

open IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}

lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl

lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff

lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h

lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]

lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]

lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm

lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm

lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)

lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral

lemma jointDegree_le_of_mem (F : IntermediateField ℚ K) [NumberField F]
    (h : ∀ i, x i ∈ F) :
    jointDegree x ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right (jointField_le.mpr h)

lemma jointDegree_mono_of_pos (hy : 0 < jointDegree y) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  have := jointDegree_pos_iff.mp hy
  jointDegree_le_of_mem (jointField y) h

variable [Algebra.IsAlgebraic ℚ K]

lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)

lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _

lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)

lemma jointDegree_mono (hy : (Set.range y).Finite) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono_of_pos (jointDegree_pos hy) h

lemma jointDegree_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    jointDegree (fun i ↦ x (f i)) ≤ jointDegree x :=
  jointDegree_mono hx fun i ↦ mem_jointField x (f i)

lemma minpoly_degree_le_jointDegree (hx : (Set.range x).Finite) (i : ι) :
    (minpoly ℚ (x i)).natDegree ≤ jointDegree x := by
  rw [← jointDegree_const (ι := Unit)]
  exact jointDegree_comp_le hx (fun _ ↦ i)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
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

namespace FinPlace

variable (v : FinPlace K)

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

end FinPlace

namespace Place

variable (v : Place K)

open Filter

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.mean_arch _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)

end

namespace Emb

attribute [local instance] primes_fact

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

variable {E : Type*} [Field E]

lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)

lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

/-! ## Product formula and integrality -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

private lemma log_pair (a : K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0 := by
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  have h : (fun v : Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)) := by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf := Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf, (mean_comp_place i _ hf).trans (Place.product_formula y)⟩

lemma light_log (x : K) : light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1

lemma product_formula (x : K) : mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2

end

/-! ## Local contributions -/

variable {x : ι → K}

lemma abv_le_exp_logs (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)

/-- The log-sup is at most `a` as long as the family is nonzero and
`exp a` is an upper bound. -/
lemma logs_le (hne : x ≠ 0) {a : ℝ} (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logs x ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  have hbd : BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_, Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)

lemma abv_le_exp_logsAff (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)

lemma logsAff_nonneg (hx : (Set.range x).Finite) : 0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

namespace Place

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dite_eq_left (And.intro hx h)]
  rfl

lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dite_eq_right hx]

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)

end

section

variable [NumberField K] {x : ι → K}

lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm

lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)

lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))

end

/-! ## Mean logs -/

variable [CharZero K]

namespace Emb

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)

lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)

lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)

private lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)

end Emb

lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge

lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _

lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _

/-! ## Local bounds and denominators -/

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')

lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h

lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)

section Reindex

variable {x : ι → K} {y : κ → K}

lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j

lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h

lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)

lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)

end Reindex

section Powers

@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]

end Powers

/-! ## Arithmetic -/

/-! ## Lower bounds -/

section

variable (v : Emb K)

lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)

lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)

end

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

end Finite

/-- Every open subgroup is some `GK`. -/
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory


open scoped Often

namespace Often

variable {δ δ' : ℝ} {P P' : GQ → Prop}

lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩

lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)

lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩

lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)

end Often

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

end MatSmall
end small

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_Lower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading test and lower bound -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith MixedTate.Kalman Matrix
open Real (exp)

variable {b : Type} [Fintype b]

variable [DecidableEq b]

variable {s : ℕ} {K : IntermediateField ℚ ℂ}
variable {P : GL b ℂ} {B : ℝ} {f : b → qbar} {e : b → ℤ}

theorem admissible_of_test {p : Nat.Primes} {v : b → ℤ}
    (t : Test s p K P B f e v) : Admissible s K B f e :=
  { t with }

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_World
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Label game via mobile sensor: statements

We state the two laws deduced from the `MobilePrinciple` and
`AmpPrinciple` respectively. The first is for qualitative rigidity
(and feeds into P5), while the second is for quantitation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp)

lemma cfg_n (s p B) : (cfg s p B).n = level s p := rfl
lemma cfg_ell (s p B) : (cfg s p B).ℓ = overhead s B := rfl

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩

end

end GLBound

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.reduce_vals _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hyperplane samples

A family of sample data for the mobile sensor. At each label we want to
allow the full range of de Rham inputs in a hyperplane kernel. The
hyperplane can itself be parametrized, but by common parameters across
all samples (useful in the p-adic application).

`graph` is the simpler case of a single hyperplane. The main result
`exists_good_graph` says good sample behavior follows from having enough
torsion labels transverse (in an archimedean sense) to this hyperplane.
The proof transports a grid by elementary linear algebra. All size
assumptions are explicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)

variable {B : Type} [Fintype B]

section Skew

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_skew (σ : R →+* S) (f x y : B → R) :
    σ ∘ (skew f x y) = skew (σ ∘ f) (σ ∘ x) (σ ∘ y) := by
  funext i
  simp [skew, dotProduct]

theorem exists_skew_eq {K : Type*} [Field K] {f : B → K} (hf : f ≠ 0)
    {v : B → K} (hv : f ⬝ᵥ v = 0) : ∃ x y, skew f x y = v := by
  classical
  obtain ⟨i, hi : f i ≠ 0⟩ := Function.ne_iff.mp hf
  exact ⟨Pi.single i (f i)⁻¹, v, by simp [skew, hi, hv]⟩

end Skew
section Norm

variable {K : Type} [NormedField K] {r s : ℝ}

theorem norm_dot_le_exp {x y : B → K} (hx : ∀ i, ‖x i‖ ≤ exp r)
    (hy : ∀ i, ‖y i‖ ≤ exp s) :
    ‖x ⬝ᵥ y‖ ≤ exp (r + s + log (Fintype.card B)) :=
  norm_sum_le_exp fun i => norm_mul_le_exp (hx i) (hy i)

theorem norm_sub_le_exp {x y : K} (hx : ‖x‖ ≤ exp r) (hy : ‖y‖ ≤ exp s) :
    ‖x - y‖ ≤ exp (max r s + 1) :=
  sub_eq_add_neg x y ▸ norm_add_le_exp hx (by simpa only [norm_neg] using hy)

private theorem norm_mul_of_unit {x y : K} (hx : ‖x‖ ≤ exp r)
    (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ exp r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

theorem norm_skew {f x y : B → K} (hf : ∀ i, ‖f i‖ ≤ exp r)
    (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp (r + log (Fintype.card B) + 1) := by
  have h {z : B → K} (hz : UnitBound z) :=
    norm_sum_le_exp fun i => norm_mul_of_unit (hf i) (hz i)
  simpa only [max_self] using!
    norm_sub_le_exp (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))

theorem norm_skew_ultra [IsUltrametricDist K] {f x y : B → K}
    (hf : ∀ i, ‖f i‖ ≤ exp r) (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp r := by
  have h {z : B → K} (hz : UnitBound z) : ‖f ⬝ᵥ z‖ ≤ exp r :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun i _ =>
      norm_mul_of_unit (hf i) (hz i)
  rw [skew, Pi.sub_apply, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg]
  exact max_le (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))

end Norm

variable {τ : Type} [Fintype τ]

variable {c : Config} {l : Labels B c}

section Formula
variable {F : Matrix τ B qbar} {K : Type} [Field K]
variable (σ : qbar →+* K)

private theorem family_apply (u : (family c F l).Param → K) (s : Sample B c) :
    (family c F l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* F.map σ)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change τ ⊕ (Sample B c × Bool × B) → K at u
  change eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]

theorem family_surj (l : Labels B c)
    {t : τ → K} (ht : t ᵥ* F.map σ ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (t ᵥ* F.map σ) ⬝ᵥ v s = 0) :
    ∃ u, (family c F l).atPlace σ u = v := by
  choose x y h using fun s => exists_skew_eq ht (hv s)
  use Sum.elim t (fun i => cond i.2.1 (y i.1 i.2.2) (x i.1 i.2.2))
  funext s
  erw [family_apply]
  exact h s

end Formula

section Size
variable {F : Matrix τ B qbar} {K : Type} [NormedField K]
variable (σ : qbar →+* K)
variable {u : (family c F l).Param → K} {r : ℝ}

theorem family_bound (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤
      exp (r + log (Fintype.card τ) + log (Fintype.card B) + 1) := by
  rw [family_apply]
  refine norm_skew ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact norm_sum_le_exp fun j => norm_mul_of_unit (hF _ _) (hu _)

theorem family_bound_ultra [IsUltrametricDist K]
    (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤ exp r := by
  rw [family_apply]
  refine norm_skew_ultra ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun j _ =>
    norm_mul_of_unit (hF _ _) (hu _)

end Size

variable {f : B → qbar}

section Graph
variable {K : Type} [Field K]
variable (σ : qbar →+* K)

theorem graph_dot (u : (graph c f l).Param → K) (s : Sample B c) :
    (σ ∘ f) ⬝ᵥ (graph c f l).atPlace σ u s = 0 := by
  rw [family_apply, show
      (fun i => u (Sum.inl i)) ᵥ* (replicateRow Unit f).map σ =
        u (Sum.inl ()) • (σ ∘ f)
      by ext; simp [vecMul, dotProduct]]
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

omit [Fintype B] in
theorem postcomp_ne_zero (hf : f ≠ 0) : σ ∘ f ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩

theorem graph_surj (l : Labels B c) (hf : f ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (σ ∘ f) ⬝ᵥ v s = 0) :
    ∃ u, (graph c f l).atPlace σ u = v := by
  have e : (1 : Unit → K) ᵥ* (replicateRow Unit f).map σ = σ ∘ f := by
    ext; simp [vecMul, dotProduct]
  refine family_surj (t := 1) σ l ?_ ?_
  · exact e ▸ postcomp_ne_zero σ hf
  · exact e ▸ hv

end Graph

section Projection

variable {K : Type} [NormedField K] {g : B → K}

/-- A coordinate correction into the hyperplane. -/
theorem correct (w : B → K) {i : B} (hi : g i ≠ 0) :
    ∃ v, g ⬝ᵥ v = 0 ∧ (∀ j, j ≠ i → v j = w j) ∧
      ∀ j, ‖v j - w j‖ ≤ ‖(g ⬝ᵥ w) / g i‖ := by
  classical
  refine ⟨w - Pi.single i ((g ⬝ᵥ w) / g i), ?_, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_single, mul_div_cancel₀ _ hi, sub_self]
  · intro j h
    simp [h]
  · intro j
    by_cases h : j = i <;> simp [h]
    positivity

end Projection

variable [DecidableEq B]

theorem P_sumPoint (P : GL B ℂ) (n : ℕ) (z : B → ℂ) (x : B → ℤ) :
    P.val *ᵥ SumPoint P n z x = z + P.val *ᵥ frac n x := by
  rw [SumPoint, mulVec_add, mulVec_mulVec, Units.mul_inv, one_mulVec]

private theorem reflection {f : B → ℂ} (hf : f ≠ 0) :
    ∃ (i : B) (T : GL B ℂ), GLBound 0 T ∧
      ∀ v, f ⬝ᵥ v = (-f i) * (T.val *ᵥ v) i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hf
  have : Nonempty B := ⟨k⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖f i‖) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_implies] at hi
  have hpos : 0 < ‖f i‖ := (norm_pos_iff.mpr (show f k ≠ 0 from hk)).trans_le (hi k)
  have hn := norm_pos_iff.mp hpos
  let g := (-f i)⁻¹ • f
  have he : g i = -1 := by simp [g, hn]
  let T := updateRow 1 i g
  have ht (x) : T *ᵥ x = x + Pi.single i (g ⬝ᵥ x - x i) := by
    unfold T
    rw [updateRow_mulVec, one_mulVec]
    ext j
    by_cases h : j = i <;> simp [h]
  have ht2 : T * T = 1 := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec, one_mulVec]
    unfold T at ht ⊢
    rw [updateRow_mulVec, one_mulVec, ht, dotProduct_add, dotProduct_single, he]
    ext j
    by_cases h : j = i <;> simp [h]
  have hb : MatSmall 0 T := by
    intro j k
    unfold T
    rw [Real.exp_zero]
    rcases eq_or_ne j i with rfl|h
    · rw [updateRow_self]
      simp only [g, Pi.smul_apply, smul_eq_mul, norm_div, norm_neg, ← div_eq_inv_mul]
      exact (div_le_one hpos).mpr (hi k)
    · rw [updateRow_ne h, Matrix.one_apply]
      split <;> simp
  refine ⟨i, ⟨T, T, ht2, ht2⟩, ⟨hb, hb⟩, fun v => ?_⟩
  change _ = (-f i) * (T i ⬝ᵥ v)
  unfold T g
  rw [updateRow_self, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ (neg_ne_zero.mpr hn)]

theorem Samples.GridAligned.good {z : Samples B c} {P : GL B ℂ}
    (h : z.GridAligned P c.s c.ℓ) : z.Good P := by
  obtain ⟨u, x, M, g, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨u, x, M.val, g, h1, h2, h3, h4.1, h5, h6, h7⟩

/--
If torsion fractions can take sufficiently separated values under
the form, graph samples can give good interpolation. Indeed after
applying `P`, one can set all but one of the coordinates independently
(and with size control); in place of that last coordinate read a
normalized version of the form.
-/
theorem exists_good_graph {R r U : ℝ} {P : GL B ℂ}
    (hr : r ≤ R) (hR : 1 ≤ R) (hb : log (Fintype.card B) ≤ R)
    (hell : 10 * R ≤ c.ℓ)
    (hP : GLBound R P)
    (hf : f ≠ 0) (hfr : ∀ i, ‖refHom (f i)‖ ≤ exp R)
    (x : Fin (c.D B) → B → ℤ) (hx : ∀ j i, ‖frac c.n (x j) i‖ ≤ exp r)
    (hsep : ∀ j k, j ≠ k → exp (R - U) ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x j)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x k))‖) :
    ∃ l : Labels B c,
      (∀ s, ∃ j, l s = reduce c.n (x j)) ∧ (graph c f l).GridAligned P r U := by
  obtain ⟨i, T, hT, ht⟩ := reflection (postcomp_ne_zero refHom hf)
  let z j := P.val *ᵥ frac c.n (x j)
  let a j := (T.val *ᵥ z j) i
  let grid (s : Sample B c) (k : B) := a (s k)
  let v s := (T⁻¹).val *ᵥ grid s - z (s i)
  have hv (s) : (refHom ∘ f) ⬝ᵥ v s = 0 := by
    rw [ht]
    simp [v, mulVec_sub, grid, a]
  have hz j k : ‖z j k‖ ≤ exp (3 * R) :=
    (norm_dot_le_exp (hP.1 k) (hx j)).trans (Real.exp_le_exp.mpr (by linarith only [hr, hb]))
  have ha j : ‖a j‖ ≤ exp (4 * R) :=
    (norm_dot_le_exp (hT.1 i) (hz j)).trans (Real.exp_le_exp.mpr (by linarith only [hb]))
  let l (s : Sample B c) := reduce c.n (x (s i))
  obtain ⟨u, hu⟩ := graph_surj refHom l hf hv
  refine ⟨l, (fun s => ⟨s i, rfl⟩), u, (fun s => x (s i)), T * P, (fun _ => a),
    ?_, (fun _ => rfl), (fun s => hx (s i)), ?_, ?_, ?_, ?_⟩
  · intro s k
    rw [hu]
    have h : ‖((T⁻¹).val *ᵥ grid s) k‖ ≤ exp (5 * R) :=
      (norm_dot_le_exp (y := grid s) (hT.2 k) (fun i => ha _)).trans
        (Real.exp_le_exp.mpr (by linarith only [hb]))
    refine (norm_sub_le_exp h (hz _ _)).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left (by linarith only [hR])]
    linarith only [hR, hell]
  · constructor
    · exact (MatSmall.mul hT.1 hP.1).mono (by linarith only [hR, hb, hell])
    · rw [_root_.mul_inv_rev]
      exact (MatSmall.mul hP.2 hT.2).mono (by linarith only [hR, hb, hell])
  · intro s k
    rw [hu, Units.val_mul, ← mulVec_mulVec, P_sumPoint]
    change (T.val *ᵥ (v s + z (s i))) k = _
    simp [v, grid]
  · intro _ j
    exact (ha _).trans (Real.exp_le_exp.mpr (by linarith only [hR, hell]))
  · intro _ j k hj
    have h := hsep j k hj
    rw [ht, ht, ← mul_sub, norm_mul, norm_neg, sub_eq_add_neg R, Real.exp_add] at h
    exact le_of_mul_le_mul_left (h.trans
      (mul_le_mul_of_nonneg_right (hfr i) (norm_nonneg _))) (Real.exp_pos _)

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_WorldProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# World rigidity: interpreting the label game

The `MobilePrinciple` (respectively `AmpPrinciple`) is violated if we can find
samples that are simultaneously good and collapsing.

* Choose the `graph` samples, allowing **all** de Rham inputs annihilated
  by the test functional. Good sample behavior now just needs many distinct
  readings from a short set of lift vectors; the graph lemma lets us
  coordinate these into a high-dimensional grid.
* A winning strategy collapses the samples via tiny shifts. After a Galois
  action and return to the reference marking the de Rham inputs are still
  in the same kernel (coefficients fixed). Thus to make the shift of
  labels by a multiple of the impulse, we just need to correct back into
  that kernel after the compensating change to the de Rham vectors. This
  is a high-precision correction because reading the impulse gives almost
  zero!
* Ordinary test: multiples of the transverse vector give the distinct readings.
* Amplification test: use multiples of the impulse itself. The small
  separation is adequate here, and now a winning strategy *always* exists
  by the control law. This is what forbids readings of the borderline size.

All dependencies on numerical scale inequalities are isolated in
`WorldScales`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Arith
open Real (exp log)

/-! ## Charging samples -/

/-- Base the charge function on local heights of a tuple plus a fixed
archimedean margin. -/
theorem Charge.of_tuple_arch {ι : Type*} [Finite ι] (x : ι → qbar)
    {H C : ℝ} (hC : 0 ≤ C) (hH : affineHeight x + C ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v (r + v.arch C)) :
    Charge H Bound := by
  have hx := Set.finite_range x
  refine ⟨fun v => v.logsAff x + v.arch C,
    (Emb.light_logsAff hx).add (Emb.light_arch C),
    fun v => add_nonneg (v.logsAff_nonneg hx) (v.arch_nonneg hC), ?_, ?_⟩
  · rwa [Emb.mean_add, Emb.mean_logsAff hx, Emb.mean_arch]
  intro v
  exact h v _ (v.logsAff_nonneg hx)
    (fun i => (v.norm_cHom _).le.trans (v.abv_le_exp_logsAff hx i))

variable {τ b : Type} [Fintype τ] [Fintype b]
    {c : Config} {F : Matrix τ b qbar} {l : Labels b c}

theorem family_valid_tuple {ι : Type} [Finite ι] (x : ι → qbar)
    (idx : τ → b → ι) (hF : ∀ i j, F i j = x (idx i j))
    (h : affineHeight x + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid := by
  have hC : 0 ≤ log (Fintype.card τ) + log (Fintype.card b) + 1 :=
    add_nonneg (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      zero_le_one
  apply Charge.of_tuple_arch x hC (by simpa only [← add_assoc] using h)
  intro v r _ hx u hu s j
  have hF' : ∀ i j, ‖v.cHom (F i j)‖ ≤ exp r := by
    simpa only [hF] using fun i j => hx (idx i j)
  by_cases hv : v.base = none
  · simpa only [Emb.arch, ite_eq_left hv, ← add_assoc] using family_bound v.cHom hF' hu s j
  · have := completedAt.isUltrametricDist hv
    simpa only [Emb.arch, ite_eq_right hv, add_zero] using family_bound_ultra v.cHom hF' hu s j

theorem graph_valid {f : b → qbar}
    (h : affineHeight f + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (graph c f l).Valid := by
  apply family_valid_tuple f (fun _ j => j) (fun _ _ => rfl)
  simpa using h

end OAI.NumberTheory.Transcendence.Mobile

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)

variable {s : ℕ} {p : Nat.Primes} {B : ℝ} {b : Type}

lemma le_bits (s : ℕ) (hB : 1 ≤ B) : B ≤ bits s B :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

lemma s_le_bits (s : ℕ) (hB : 1 ≤ B) : (s:ℝ) ≤ bits s B := by
  have h : (s:ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  exact h.trans (le_mul_of_one_le_right (by positivity) hB)

lemma log_card_le [Fintype b] (h : Fintype.card b ≤ s)
    (hpos : 0 < Fintype.card b) : log (Fintype.card b) ≤ s :=
  (Real.log_le_self (by positivity)).trans (Nat.cast_le.mpr h)

lemma WorldBounds.ten [Fintype b] (h : WorldBounds s p B b) :
    10 * bits s B ≤ (cfg s p B).ℓ := by
  have : 1 ≤ (level s p : ℝ) := by exact_mod_cast NeZero.one_le
  exact (le_add_of_nonneg_right (Real.log_nonneg this)).trans h.ell

lemma mass_degree {d : ℕ} (hd : 0 < d) (hds : d ≤ 2^s) :
    (cfg s p B).mass ≤ (d : ℝ)⁻¹ := by
  change exp (-((s:ℝ)^2)) ≤ _
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  calc
    (d:ℝ) ≤ 2 ^ s := by exact_mod_cast hds
    _ ≤ exp 1 ^ s := by
      gcongr
      linarith only [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) s

lemma primary_le : primary s p ≤ level s p :=
  Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)

section Multiples

lemma reduce_multiple (n t : ℕ) (v : b → ℤ) :
    reduce n (multiple t v) = fun i => t * (v i : ZMod n) := by
  funext i
  simp only [reduce, multiple, Int.cast_mul, Int.cast_natCast]

lemma norm_frac_multiple (n t : ℕ) (v : b → ℤ) (i : b) :
    ‖frac n (multiple t v) i‖ = t * ‖v i‖ / n := by
  simp [frac, multiple, Int.norm_eq_abs]

variable [Fintype b] [DecidableEq b]
    (P : GL b ℂ) (f : b → qbar) (v : b → ℤ)

lemma read_frac (n t : ℕ) :
    (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple t v)) =
      (t / (n : ℂ)) * reading P f v := by
  have hf : frac n (multiple t v) = (t / (n : ℂ)) • (fun i => (v i : ℂ)) := by
    funext i
    simp only [frac, multiple, Int.cast_mul, Int.cast_natCast,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf, mulVec_smul, dotProduct_smul]
  rfl

lemma separation {n : ℕ} [NeZero n] {j k : ℕ} (h : j ≠ k) {a q : ℝ}
    (ha : a + log n ≤ q)
    (hr : exp q ≤ ‖reading P f v‖) :
    exp a ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple j v)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple k v))‖ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [read_frac, read_frac, ← sub_mul, ← sub_div, div_mul_eq_mul_div,
    norm_div, norm_mul, Complex.norm_natCast]
  apply (le_div_iff₀ hn).mpr
  have h1 := Real.exp_le_exp.mpr ha
  rw [Real.exp_add, Real.exp_log hn] at h1
  refine h1.trans (hr.trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
  have hd : 1 ≤ |(j : ℤ) - k| := by rw [le_abs]; omega
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast k,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hd

end Multiples

/-! ## Tiny shifts -/

variable [Fintype b] [DecidableEq b]
    {P : GL b ℂ} {f : b → qbar} {e : b → ℤ}

local notation "c" => cfg s p B

lemma WorldBounds.graph_tiny (h : WorldBounds s p B b)
    {H : ℝ} (hH : H ≤ hcap s B)
    {σ : GQ} (hσ : conjHom σ ∘ f = refHom ∘ f)
    {i : b} (hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖)
    (he : ∀ i, ‖e i‖ ≤ 2 ^ s)
    (htiny : ‖reading P f e‖ ≤ exp (-(precision s * B)))
    {g : GL b (ZMod (c).n)}
    {l l' : Labels b c}
    (t : Sample b c → ℕ) (ht : ∀ a, t a ≤ primary s p)
    (ht' : ∀ a, g.val *ᵥ l a + reduce (c).n (multiple (t a) e) = l' a) :
    Tiny (graph c f l) (graph c f l') P H σ g := by
  have hin : (refHom ∘ f) i ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hi)
  have hf : f ≠ 0 := Function.ne_iff.mpr ⟨i, (map_ne_zero refHom).mp hin⟩
  intro u _
  let desired (a : Sample b c) :=
    (graph c f l).atPlace (conjHom σ) u a - P.val *ᵥ frac (c).n (multiple (t a) e)
  choose v hv _ hnorm using fun a => correct (desired a) hin
  obtain ⟨u', hu'⟩ := graph_surj refHom l' hf hv
  refine ⟨u', fun a => multiple (t a) e, ht', ?_, ?_⟩
  · intro a j
    rw [norm_frac_multiple]
    apply le_trans _ h.tiny
    rw [cfg_n]
    gcongr
    · exact ht a
    · exact he j
  intro a j
  rw [hu']
  apply (hnorm a j).trans
  have hz := graph_dot (conjHom σ) u a
  rw [hσ] at hz
  unfold desired
  rw [dotProduct_sub, hz, zero_sub, read_frac,
      norm_div, norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hn : 0 < ((c).n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (level s p))
  have ht1 : (t a : ℝ) / (c).n ≤ 1 :=
    (div_le_one hn).mpr (Nat.cast_le.mpr ((ht a).trans primary_le))
  calc
    _ ≤ (1 * exp (-(precision s * B))) / exp (-(bits s B)) := by gcongr
    _ ≤ _ := by
      rw [one_mul, ← Real.exp_sub, Real.exp_le_exp]
      have hstep : (c).stepPrec H ≤ (c).stepPrec (hcap s B) := by
        unfold Config.stepPrec
        gcongr
      linarith only [hstep, h.step]

/-! ## Applying the test data -/

lemma functional_ne {q : ℝ} (h : exp q ≤ ‖reading P f e‖) : f ≠ 0 := by
  intro hf
  have : reading P f e = 0 := by simp [reading, hf, dotProduct]
  rw [this, norm_zero] at h
  exact (Real.exp_pos q).not_ge h

variable {K : IntermediateField ℚ ℂ}

section
omit [DecidableEq b]

lemma Admissible.dim (a : Admissible s K B f e) : Fintype.card b ≤ s :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans a.dim_le

lemma Admissible.conj (a : Admissible s K B f e) {σ : GQ} (h : σ ∈ GK K) :
    conjHom σ ∘ f = refHom ∘ f := by
  funext i
  exact congrArg refHom ((mem_GK K).mp h _ (a.defined_over i))

lemma Admissible.valid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (l : Labels b c) : (graph c f l).Valid :=
  graph_valid (by
    linarith only [le_bits s a.height_ge, s_le_bits s a.height_ge, h.ten,
      a.height_ge, a.height_le, log_card_le a.dim h.valid.b_pos])

end
variable [NumberField K]

section
omit [DecidableEq b]

lemma Admissible.joint (a : Admissible s K B f e) :
    jointDegree f * affineHeight f ≤ bits s B := by
  have h : jointDegree f ≤ 2 ^ s := by
    rw [← jointDegree_map refHom f]
    exact (jointDegree_le_of_mem K a.defined_over).trans a.field_le
  exact mul_le_mul (by exact_mod_cast h) a.height_le (affineHeight_nonneg _) (by positivity)

lemma Admissible.norm_le (a : Admissible s K B f e) (i : b) :
    ‖refHom (f i)‖ ≤ exp (bits s B) :=
  (Emb.abv_le_affineHeight ⟨none, refHom⟩ (Set.finite_range f) i).trans
    (Real.exp_le_exp.mpr a.joint)

end

/-! ## Grids -/

lemma Admissible.grid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (hP : GLBound (bits s B) P) {r U q : ℝ}
    (hr : r ≤ bits s B)
    (hq : (bits s B - U) + log (level s p) ≤ q)
    {v : b → ℤ}
    (hlift : ∀ i, (c).D b * ‖v i‖ / level s p ≤ exp r)
    (hread : exp q ≤ ‖reading P f v‖)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b c, (∀ x, l x ∈ W) ∧ (graph c f l).GridAligned P r U := by
  obtain ⟨l, hm, hg⟩ := exists_good_graph hr
    (a.height_ge.trans (le_bits s a.height_ge))
    ((log_card_le a.dim h.valid.b_pos).trans (s_le_bits s a.height_ge))
    h.ten hP (functional_ne hread) a.norm_le (fun j => multiple j.val v)
    (fun j i => by
      rw [norm_frac_multiple]
      apply le_trans _ (hlift i)
      rw [cfg_n]
      gcongr
      exact j.isLt.le)
    (fun _ _ hj => separation _ _ _ (Fin.val_ne_of_ne hj) hq hread)
  refine ⟨l, fun x => ?_, hg⟩
  obtain ⟨j, hj⟩ := hm x
  rw [hj, reduce_multiple]
  exact hW _

lemma ordinary_grid {v : b → ℤ} (test : Test s p K P B f e v)
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b c, (∀ x, l x ∈ W) ∧ (graph c f l).Good P := by
  obtain ⟨l, hm, hg⟩ := (admissible_of_test test).grid h hP
    (s_le_bits s test.height_ge) (U := (c).ℓ) (q := -B) (by
      rw [cfg_ell]
      linarith only [le_bits s test.height_ge, test.height_ge, h.ell])
    (fun i => by
      have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (level s p))
      apply le_trans _ (Real.one_le_exp (by positivity))
      rw [div_le_one hn, mul_comm]
      exact (mul_le_mul_of_nonneg_left h.grid (norm_nonneg _)).trans (test.lift_le i))
    test.separation hW
  exact ⟨l, hm, hg.good⟩

/-! ## Terminality and collapse -/

/-- Once there are few distinct labels, terminality follows: after
conjugation, some (possibly conjugated) functional kills the de Rham input. -/
lemma WorldBounds.terminal (h : WorldBounds s p B b)
    (hf : f ≠ 0)
    {W : Set (b → ZMod (level s p))} (hw : W.ncard ≤ lastWidth s)
    {l : Labels b c} (hm : ∀ a, l a ∈ W)
    (σ : GQ) (g : GL b (ZMod (c).n)) :
    Terminal (graph c f l) P σ g := by
  classical
  intro u _
  let normal := conjHom σ ∘ f
  let lift x := Layout.vals (g.val *ᵥ x)
  let response x := normal ⬝ᵥ (P.val *ᵥ frac (c).n (lift x))
  refine ⟨fun a => lift (l a), normal ᵥ* P.val, W.toFinset.image response,
    fun a => Layout.reduce_vals _,
    fun a => (Layout.vals_bound _).mono (by unfold Config.frameBound; positivity), ?_, ?_, ?_⟩
  · intro h0
    apply postcomp_ne_zero (conjHom σ) hf
    have h1 := congrArg (· ᵥ* P⁻¹.val) h0
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using h1
  · rw [Set.ncard_eq_toFinset_card'] at hw
    exact (Nat.cast_le.mpr (Finset.card_image_le.trans hw)).trans h.plane
  · intro a
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add]
    unfold normal
    rw [graph_dot, zero_add]
    exact Finset.mem_image.mpr ⟨l a, Set.mem_toFinset.mpr (hm a), rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J]

lemma WorldBounds.collapse (h : WorldBounds s p B b)
    {w : World b c J} {gal : GK K →* GL b (ZMod (level s p))}
    (input : WorldInputs w gal)
    (a : Admissible s K B f e) (hf : f ≠ 0)
    (htiny : ‖reading (w.P false) f e‖ ≤ exp (-(precision s * B)))
    {d : ℕ} {W} (win : Win s p K gal e d W)
    {l : Labels b c} (hm : ∀ x, l x ∈ W) :
    Collapse w (graph c f l) d := by
  obtain ⟨i, hne : f i ≠ 0⟩ := Function.ne_iff.mp hf
  have hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg a.joint)).trans
      (Emb.le_abv_affineHeight ⟨none, refHom⟩ (Set.finite_range f) hne)
  induction d generalizing W l with
  | zero =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, input.localizes,
      (Often.fixing K).mono (mass_degree Module.finrank_pos a.field_le)
        (fun σ hσ => ⟨_, input.remarks ⟨σ, hσ⟩, h.terminal hf win hm σ _⟩)⟩
  | succ d ih =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, .inl ⟨input.localizes, win.mono le_rfl ?_⟩⟩
    rintro σ ⟨hσ, W', win', hall⟩
    choose t ht ht' using fun x => hall (l x) (hm x)
    let l' : Labels b c :=
      fun x => (gal ⟨σ, hσ⟩).val *ᵥ l x + reduce (c).n (multiple (t x) e)
    have hm' (x) : l' x ∈ W' := by simpa only [l', reduce_multiple] using ht' x
    exact ⟨_, _, input.remarks ⟨σ, hσ⟩,
      h.graph_tiny input.capped (a.conj hσ) hi a.impulse_le htiny t ht (fun _ => rfl),
      ih win' hm'⟩

/-! ## World laws -/

lemma depth_le {x : ℝ} (h : x ≤ exp ((s:ℝ)^2)) : x ≤ (c).maxDepth := by
  change x ≤ exp (2 * (s:ℝ)^2)
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (s:ℝ)]))

theorem WorldLaw.assemblyStep (m : MobilePrinciple)
    (scales : WorldScales) : WorldLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [scales, Filter.eventually_ge_atTop S] with s scale hs
  intro p B K _ b _ _ J _ _ _ w gal input good f e v test d hd W contain win
  have : Nonempty b := ⟨w.r⟩
  have a := admissible_of_test test
  have h := scale p test.prime_le B a.height_ge b a.dim
  obtain ⟨l, hm, hg⟩ := ordinary_grid test h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) contain
  exact obstruction b _ hs h.valid J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne test.separation) test.tiny win hm)

end OAI.NumberTheory.Transcendence.LoopD
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos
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

private theorem ec53842_526_1_9 :
    ∀ {f g : Real → Prop}, @Eq (Real → Prop) f g → ∀ (a : Real), @Eq Prop (f a) (g a) :=
  @congrFun' Real Prop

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

private theorem ec53842_526_1_172 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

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

private theorem ec53842_526_1_231 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_172 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_273 :
    ∀ (x : @Subtype Nat ec53842_526_1_4), ec53842_526_1_4 (@Subtype.val Nat ec53842_526_1_4 x) :=
  @Subtype.prop Nat ec53842_526_1_4

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_316 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_202 (nat_lit 1)

private theorem ec53842_526_1_318 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_231 (nat_lit 1)

private theorem ec53842_526_1_320 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_526_1_234 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_526_1_234

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_355 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec53842_526_1_202 (nat_lit 0)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_420 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_440 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s ec53842_526_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_454 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_462 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_475 :
    @Eq Real ec53842_526_1_335 ec53842_526_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec53842_526_1_335

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_595 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_624 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_631 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s ec53842_526_1_464 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_637 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_526_1_369 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_656 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_659 :
    ∀ (n : Nat), @Eq Real ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) → And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Nat.cast Real Real.instNatCast n)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo ec53842_526_1_520

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_713 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_526_1_537 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_537

private theorem ec53842_526_1_751 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s ec53842_526_1_369 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_753 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_754 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_765 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_520

private theorem ec53842_526_1_784 :
    @Eq Real ec53842_526_1_520 ec53842_526_1_520 :=
  @Eq.refl Real ec53842_526_1_520

private theorem ec53842_526_1_792 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s ec53842_526_1_652 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_886 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_915 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_935 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_526_1_652 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_989 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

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

private theorem ec53842_526_1_1679 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576

private theorem ec53842_526_1_1706 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec53842_526_1_1638

private theorem ec53842_526_1_1711 :
    @Eq Real ec53842_526_1_1638 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec53842_526_1_1638

private theorem ec53842_526_1_1715 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec53842_526_1_1638

private theorem ec53842_526_1_1719 :
    ∀ (y a b c : Real), @Eq Real ec53842_526_1_1638 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec53842_526_1_1638

private theorem ec53842_526_1_1781 :
    ∀ (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false ec53842_526_1_1638

private theorem ec53842_526_1_1820 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_563) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_563 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_259)

private theorem ec53842_526_1_2134 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_526_1_1638 ec53842_526_1_335

private theorem ec53842_526_1_2294 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_270 ec53842_526_1_1825 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2350 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2353 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec53842_526_1_2396 :
    @LE.le Real Real.instLE ec53842_526_1_2272 ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_2272

private theorem ec53842_526_1_2426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2306 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2306

private theorem ec53842_526_1_2435 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_2272

private theorem ec53842_526_1_2436 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_2272 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_2272) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_2272) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_2272 (nat_lit 1048576)

private theorem ec53842_526_1_2441 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 → @LT.lt Real Real.instLT ec53842_526_1_2272 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272

private theorem ec53842_526_1_2442 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 n x → @LT.lt Real Real.instLT ec53842_526_1_2272 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_2272

private theorem ec53842_526_1_2445 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_1696 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_526_1_2795 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_2361

private theorem ec53842_526_1_2808 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_2361

private theorem ec53842_526_1_2815 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 ec53842_526_1_222 ec53842_526_1_2361 :=
  ec53842_526_1_412 ec53842_526_1_2361

private theorem ec53842_526_1_2898 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_2272 → @LT.lt Real Real.instLT ec53842_526_1_2272 c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  ec53842_526_1_713 ec53842_526_1_2272

private theorem ec53842_526_1_2912 :
    @LE.le Real Real.instLE ec53842_526_1_335 ec53842_526_1_563 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_1820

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
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_218 ec53842_526_1_2745 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3162 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_214 ec53842_526_1_2717 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3190 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3141

private theorem ec53842_526_1_3196 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3141

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3152

private theorem ec53842_526_1_3244 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3141

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3152

private theorem ec53842_526_1_3538 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_222 ec53842_526_1_3269 :=
  ec53842_526_1_412 ec53842_526_1_3269

private theorem ec53842_526_1_3562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3269

private theorem ec53842_526_1_3564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3269

private theorem ec53842_526_1_3672 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 :=
  ec53842_526_1_533 ec53842_526_1_563 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec53842_526_1_2912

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
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_1576 ec53842_526_1_515 ec53842_526_1_2354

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

private theorem ec53842_526_1_4492 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  ec53842_526_1_624 ec53842_526_1_4251

private theorem ec53842_526_1_4493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  ec53842_526_1_602 ec53842_526_1_4251

private theorem ec53842_526_1_4501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_369 ec53842_526_1_4251 :=
  ec53842_526_1_751 ec53842_526_1_4251

private theorem ec53842_526_1_4522 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 d t :=
  ec53842_526_1_595 ec53842_526_1_4251

private theorem ec53842_526_1_4534 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4515

private theorem ec53842_526_1_4537 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4515 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4515

private theorem ec53842_526_1_4586 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_899 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294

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
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4952

private theorem ec53842_526_1_4985 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4952 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4952

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_969 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5354 :
    ∀ (i : Nat), ec53842_526_1_4005 i → ec53842_526_1_4005 i :=
  @ec53842_526_1_262 ec53842_526_1_4005 ec53842_526_1_4189

private theorem ec53842_526_1_5375 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_2272 :=
  (ec53842_526_1_2436 ec53842_526_1_1576 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1

private theorem ec53842_526_1_5432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538

private theorem ec53842_526_1_5588 :
    @LE.le Real Real.instLE ec53842_526_1_3282 ec53842_526_1_3673 :=
  ec53842_526_1_3769 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432

private theorem ec53842_526_1_5872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4522 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501

private theorem ec53842_526_1_6052 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4958 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947

private theorem ec53842_526_1_6097 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4522 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872

private theorem ec53842_526_1_6101 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1576 (ec53842_526_1_3728 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6110 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1804) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1804 (ec53842_526_1_3769 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4958 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052

private theorem ec53842_526_1_6295 :
    @LE.le Real Real.instLE ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (Nat.add ec53842_526_1_1463 ec53842_526_1_682) ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_357 ec53842_526_1_58) (nat_lit 0) (ec53842_526_1_2350 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2426 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2306 ec53842_526_1_1463 ec53842_526_1_682 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2306 ec53842_526_1_335 ec53842_526_1_563 ec53842_526_1_408 ec53842_526_1_649 (ec53842_526_1_2350 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) (ec53842_526_1_2353 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2306 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_490 ec53842_526_1_2426 (ec53842_526_1_2353 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53842_526_1_6332 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 (ec53842_526_1_367 ec53842_526_1_2361 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_2812) (ec53842_526_1_2795 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2812 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2812 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2812 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2812) (ec53842_526_1_2808 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4936) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2812 ec53842_526_1_512 ec53842_526_1_1329 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2812 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_2795 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4936)) (ec53842_526_1_2808 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815) (ec53842_526_1_1435 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_1329 ec53842_526_1_539 ec53842_526_1_342 ec53842_526_1_1362)).1)))

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec53842_526_1_6344 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 ec53842_526_1_6342

private theorem ec53842_526_1_6359 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (ec53842_526_1_367 ec53842_526_1_3269 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3583) (ec53842_526_1_3564 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3583 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3583 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3583 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3583) (ec53842_526_1_3562 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3583 ec53842_526_1_512 ec53842_526_1_2272 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3583 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_3564 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432)) (ec53842_526_1_3562 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (ec53842_526_1_2436 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1)))

private theorem ec53842_526_1_6360 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_526_1_1638) :=
  ec53842_526_1_318 ec53842_526_1_335 ec53842_526_1_1638 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (Nat.add ec53842_526_1_1861 ec53842_526_1_1039) ec53842_526_1_335 ec53842_526_1_1778 ec53842_526_1_466 (Nat.mul (nat_lit 2) ec53842_526_1_708) ec53842_526_1_5631 (ec53842_526_1_3190 ec53842_526_1_1638 ec53842_526_1_708 (nat_lit 2) (ec53842_526_1_3153 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3141 ec53842_526_1_1861 ec53842_526_1_1039 Bool.true Bool.true (ec53842_526_1_3196 ec53842_526_1_1648 Bool.true (nat_lit 1) (ec53842_526_1_3244 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_629 ec53842_526_1_1003 (ec53842_526_1_3190 ec53842_526_1_335 ec53842_526_1_437 (nat_lit 69) (ec53842_526_1_3153 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3141 ec53842_526_1_1638 ec53842_526_1_600 (nat_lit 100) (ec53842_526_1_3156 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3196 ec53842_526_1_674 Bool.true (nat_lit 37) (ec53842_526_1_3244 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3141) ec53842_526_1_5631 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec53842_526_1_6377 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (ec53842_526_1_367 ec53842_526_1_4236 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_4428) (ec53842_526_1_4438 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4428 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4428 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_4428 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_4428) (ec53842_526_1_4462 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4428 ec53842_526_1_512 ec53842_526_1_3673 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4428 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4438 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854)) (ec53842_526_1_4462 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (ec53842_526_1_3799 ec53842_526_1_335 (ec53842_526_1_3728 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703)).1)))

private theorem ec53842_526_1_6386 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_2272 :=
  ec53842_526_1_637 ec53842_526_1_4251 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_2272 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4515 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4493 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6097)) (ec53842_526_1_4492 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4515 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4515 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4537 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4534 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4492 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6097)) (ec53842_526_1_4493 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872) ec53842_526_1_3844)) (ec53842_526_1_4537 ec53842_526_1_1644 ec53842_526_1_2272 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4534 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4492 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872)) (ec53842_526_1_4493 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501) ec53842_526_1_5375))

private theorem ec53842_526_1_6388 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 :=
  ec53842_526_1_637 ec53842_526_1_4829 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_3673 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4952 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4972 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4967 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4952 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4952 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4985 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4980 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4967 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4972 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052) ec53842_526_1_3844)) (ec53842_526_1_4985 ec53842_526_1_1644 ec53842_526_1_3673 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4980 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4967 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052)) (ec53842_526_1_4972 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) ec53842_526_1_6101))

private theorem ec53842_526_1_6426 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3835 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6430 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_140 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_140 s)

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53842_526_1_140 s)

private theorem ec53842_526_1_6437 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_228)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_228

private theorem ec53842_526_1_6438 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_272)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_272

private theorem ec53842_526_1_6443 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_2410 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_2410 s)

private theorem ec53842_526_1_6450 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3831 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6458 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.2

private theorem ec53842_526_1_6460 :
    ∀ (s n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53842_526_1_140 s)

private theorem ec53842_526_1_6466 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).2

private theorem ec53842_526_1_6468 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53842_526_1_140 s)

private theorem ec53842_526_1_6474 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4751 ec53842_526_1_5352) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6466 s genericMarker).2

private theorem ec53842_526_1_6476 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_140 s) ec53842_526_1_6377

private theorem ec53842_526_1_6487 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_271 ec53842_526_1_1809 ec53842_526_1_2188) (ec53842_526_1_271 ec53842_526_1_1771 ec53842_526_1_2160)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.2.1.1.1

private theorem ec53842_526_1_6494 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 3) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6505 :
    ∀ (s : Nat), ec53842_526_1_2796 s → ec53842_526_1_2796 s :=
  fun (s : Nat) ↦ @ec53842_526_1_262 ec53842_526_1_2796 ec53842_526_1_3143 s

private theorem ec53842_526_1_6506 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6436 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6436 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6436 s)

private theorem ec53842_526_1_6507 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ @Fintype.card_pos b inst inst_1

private theorem ec53842_526_1_6508 :
    ∀ (s : Nat), ec53842_526_1_2528 (ec53842_526_1_140 s) → ec53842_526_1_2528 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_2528 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6512 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_140 s) ec53842_526_1_6359

private theorem ec53842_526_1_6520 :
    ∀ (s : Nat), ec53842_526_1_3857 (ec53842_526_1_140 s) → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_3857 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6525 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 2) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hB

private theorem ec53842_526_1_6540 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_1576 s

private theorem ec53842_526_1_6541 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6456 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6456 s)

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6545 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6540 s).2

private theorem ec53842_526_1_6548 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6436 s)).2

private theorem ec53842_526_1_6549 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LE.le Real Real.instLE ec53842_526_1_506 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_506 s).2

private theorem ec53842_526_1_6555 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_1604 s) B

private theorem ec53842_526_1_6560 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6473 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6473 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6473 s)

private theorem ec53842_526_1_6565 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3828 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6566 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6479 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6479 s))) (ec53842_526_1_6479 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6479 s)

private theorem ec53842_526_1_6570 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6472 s)

private theorem ec53842_526_1_6571 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6496 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6496 s))) (ec53842_526_1_6496 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6496 s)

private theorem ec53842_526_1_6581 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3864 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6582 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_140 s) ec53842_526_1_786

private theorem ec53842_526_1_6590 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s))) :=
  fun (s : Nat) ↦ ec53842_526_1_659 (ec53842_526_1_6456 s) ec53842_526_1_784

private theorem ec53842_526_1_6595 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6535 s)

private theorem ec53842_526_1_6604 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6502 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6605 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6502 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6502 s)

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

private theorem ec53842_526_1_6622 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6545 s).2.1

private theorem ec53842_526_1_6624 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).1

private theorem ec53842_526_1_6625 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6548 s).2.1

private theorem ec53842_526_1_6626 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6595 s).1

private theorem ec53842_526_1_6645 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_526_1_251 p) (ec53842_526_1_6449 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_526_1_251 p) (ec53842_526_1_6449 s)

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6656 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_6459 b inst) s hb

private theorem ec53842_526_1_6660 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 1) (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6684 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_526_1_6535 s) ec53842_526_1_259)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) (@Nat.cast Real Real.instNatCast ec53842_526_1_259)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6535 s) ec53842_526_1_259

private theorem ec53842_526_1_6692 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6593 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6593 s))) (ec53842_526_1_6593 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6593 s)

private theorem ec53842_526_1_6696 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 2) (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6697 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6523 s) ec53842_526_1_6359

private theorem ec53842_526_1_6709 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6740 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6523 s) ec53842_526_1_6377

private theorem ec53842_526_1_6742 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6593 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6692 s).1

private theorem ec53842_526_1_6745 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6758 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6522 s)).2.1

private theorem ec53842_526_1_6767 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3843 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6782 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3812 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6523 s)).2.1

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
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6589 s) B

private theorem ec53842_526_1_6818 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6824 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 1) (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6831 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6839 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_526_1_6764 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6843 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 0) (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6846 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6764 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6869 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6726 s) ec53842_526_1_6359

private theorem ec53842_526_1_6872 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_320 (ec53842_526_1_251 p) (@Nat.Prime.two_le (ec53842_526_1_251 p) (ec53842_526_1_273 p))

private theorem ec53842_526_1_6889 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6726 s) ec53842_526_1_6377

private theorem ec53842_526_1_6897 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_225 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6898 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_307 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6901 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_272 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6903 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LE.le Real Real.instLE (ec53842_526_1_6444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)).2

private theorem ec53842_526_1_6904 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_295 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6910 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3834 (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6928 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6750 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6750 s B)

private theorem ec53842_526_1_6934 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).1

private theorem ec53842_526_1_6938 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6524 b inst)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6514 s))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s)

private theorem ec53842_526_1_6941 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).1

private theorem ec53842_526_1_6948 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6954 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6764 s p) ec53842_526_1_335

private theorem ec53842_526_1_6957 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6647 s)).2.1

private theorem ec53842_526_1_6959 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).2.1

private theorem ec53842_526_1_6961 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).2.1

private theorem ec53842_526_1_6963 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6898 s).2.1

private theorem ec53842_526_1_6964 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6897 s).2.1

private theorem ec53842_526_1_6965 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6468 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_6966 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_220)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_220 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_6975 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 0) (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6984 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2898 (ec53842_526_1_6814 s) ec53842_526_1_6386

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

private theorem ec53842_526_1_7035 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7049 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) (ec53842_526_1_6602 s)

private theorem ec53842_526_1_7056 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LE.le Real Real.instLE (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_2410 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_2410 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)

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
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_560 (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_244)

private theorem ec53842_526_1_7078 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LE.le Real Real.instLE (ec53842_526_1_6602 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53842_526_1_6602 s) ec53842_526_1_198 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_7081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7085 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7098 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7110 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7133 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7137 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_7078 s).2.1

private theorem ec53842_526_1_7138 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_2528 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6508 s (ec53842_526_1_6505 s (ec53842_526_1_6474 s genericMarker).1)

private theorem ec53842_526_1_7150 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6719 s p)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6725 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s)

private theorem ec53842_526_1_7160 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6444 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1679 (ec53842_526_1_6444 p) ec53842_526_1_6338 (ec53842_526_1_6872 p)

private theorem ec53842_526_1_7175 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6450 s (ec53842_526_1_7033 s genericMarker)

private theorem ec53842_526_1_7179 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6480 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6480 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5000))).1

private theorem ec53842_526_1_7193 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7214 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_7153 s p)).1

private theorem ec53842_526_1_7222 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6526 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s)

private theorem ec53842_526_1_7228 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)

private theorem ec53842_526_1_7254 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_526_1_2355) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_2355 Bool.true (nat_lit 9)

private theorem ec53842_526_1_7256 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6513 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7264 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).1 ((ec53842_526_1_6549 s).1 ec53842_526_1_6338) (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7279 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6948 s p (ec53842_526_1_6747 s)

private theorem ec53842_526_1_7284 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_685 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7286 :
    ∀ (s : Nat) (p : Nat.Primes), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7187 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (And (@LT.lt Real Real.instLT (ec53842_526_1_7187 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7187 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (@LE.le Real Real.instLE (ec53842_526_1_7187 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_526_1_7187 s p)

private theorem ec53842_526_1_7292 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_1368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_2562 ec53842_526_1_1368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_2562 ec53842_526_1_1368 Bool.true Bool.true

private theorem ec53842_526_1_7305 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_755 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7318 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_754 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7320 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) ec53842_526_1_464 (ec53842_526_1_7220 s) :=
  fun (s : Nat) ↦ ec53842_526_1_631 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7324 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7286 s p).1

private theorem ec53842_526_1_7329 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1393 (nat_lit 2) (ec53842_526_1_140 s) (@id (ec53842_526_1_1513 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_1809 ec53842_526_1_2188 s (ec53842_526_1_6487 s genericMarker).1))

private theorem ec53842_526_1_7333 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6525 s (ec53842_526_1_7138 s genericMarker)

private theorem ec53842_526_1_7339 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7354 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7357 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7361 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7362 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6476 s (ec53842_526_1_6426 s (ec53842_526_1_7033 s genericMarker))

private theorem ec53842_526_1_7370 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).1 (ec53842_526_1_6605 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7391 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6581 s (ec53842_526_1_7175 s genericMarker)

private theorem ec53842_526_1_7398 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6565 s (ec53842_526_1_7175 s genericMarker)

private theorem ec53842_526_1_7456 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)

private theorem ec53842_526_1_7479 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6512 s (ec53842_526_1_6494 s (ec53842_526_1_7138 s genericMarker))

private theorem ec53842_526_1_7499 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7279 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7503 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6451 s B) (ec53842_526_1_6664 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_526_1_29 (ec53842_526_1_6451 s) (ec53842_526_1_6664 s) (@ec53842_526_1_170 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_526_1_6589 s) ec53842_526_1_473 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_526_1_7509 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_6903 s p).1 (ec53842_526_1_7160 p)

private theorem ec53842_526_1_7512 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_7523 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6660 s (ec53842_526_1_7333 s genericMarker)

private theorem ec53842_526_1_7525 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1393 (nat_lit 1) (ec53842_526_1_6522 s) (ec53842_526_1_7329 s genericMarker)

private theorem ec53842_526_1_7554 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6678 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6473 s) ec53842_526_1_780).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6436 s)).1 ec53842_526_1_6344)

private theorem ec53842_526_1_7598 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7264 s B hB)

private theorem ec53842_526_1_7604 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_558 (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_558 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_526_1_558 ec53842_526_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_303))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_526_1_303 (ec53842_526_1_6459 b inst) (ec53842_526_1_6507 b inst inst_1)).1

private theorem ec53842_526_1_7631 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_612 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7633 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_612 (ec53842_526_1_7601 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7636 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7637 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_612 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7644 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7649 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6996 s p) → @LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)).2.2.2.2.2.2

private theorem ec53842_526_1_7651 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7652 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7655 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7658 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7049 s (ec53842_526_1_6590 s).1 (ec53842_526_1_7193 s)

private theorem ec53842_526_1_7660 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6526 s) (ec53842_526_1_6607 s) ((ec53842_526_1_6548 s).1 ec53842_526_1_6338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s))

private theorem ec53842_526_1_7669 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7370 s B hB)

private theorem ec53842_526_1_7670 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_374 ec53842_526_1_3519 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)

private theorem ec53842_526_1_7672 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6501 s ec53842_526_1_198) (ec53842_526_1_6639 s ec53842_526_1_198) :=
  fun (s : Nat) ↦ @ec53842_526_1_42 (ec53842_526_1_6501 s) (ec53842_526_1_6639 s) (@ec53842_526_1_184 (ec53842_526_1_6457 s) (ec53842_526_1_6602 s) ec53842_526_1_1034 (ec53842_526_1_7000 s)) ec53842_526_1_198

private theorem ec53842_526_1_7677 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7286 s p).2.2.2.1 (ec53842_526_1_7214 s p)

private theorem ec53842_526_1_7699 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6776 s p B b inst)) (ec53842_526_1_140 (ec53842_526_1_6933 s b inst)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) ↦ @ec53842_526_1_80 (ec53842_526_1_6776 s p B b inst) (ec53842_526_1_6933 s b inst) ec53842_526_1_140 (@ec53842_526_1_71 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) (ec53842_526_1_6601 b inst) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s))

private theorem ec53842_526_1_7711 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6745 s (ec53842_526_1_6934 s (ec53842_526_1_7479 s genericMarker))

private theorem ec53842_526_1_7727 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6740 s (ec53842_526_1_7391 s genericMarker)))

private theorem ec53842_526_1_7735 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7740 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1116 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7742 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7753 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_1116 (ec53842_526_1_7707 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7756 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7758 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7763 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7764 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7767 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7774 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7800 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) ec53842_526_1_335 ec53842_526_1_1243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1243) :=
  fun (s : Nat) ↦ ec53842_526_1_7774 s ec53842_526_1_335 ec53842_526_1_1243

private theorem ec53842_526_1_7805 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6697 s (ec53842_526_1_6696 s (ec53842_526_1_7333 s genericMarker))))

private theorem ec53842_526_1_7851 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7854 :
    ∀ (s : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6607 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6747 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6747 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_355 (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) (ec53842_526_1_7660 s)

private theorem ec53842_526_1_7869 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1499 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7873 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1499 (ec53842_526_1_7831 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7874 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7875 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7878 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_245 ec53842_526_1_1852 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)

private theorem ec53842_526_1_7881 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7035 s (ec53842_526_1_7711 s genericMarker)

private theorem ec53842_526_1_7884 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7888 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7889 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7892 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).1 (ec53842_526_1_7370 s B hB) ((ec53842_526_1_6788 s).2.1 (ec53842_526_1_6571 s).1)

private theorem ec53842_526_1_7896 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7897 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) ec53842_526_1_186 (ec53842_526_1_6937 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7305 s ec53842_526_1_186 (ec53842_526_1_6607 s) (ec53842_526_1_6937 s) (ec53842_526_1_7320 s)

private theorem ec53842_526_1_7898 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_7284 s ec53842_526_1_186 (ec53842_526_1_6607 s) (ec53842_526_1_6937 s) (ec53842_526_1_7320 s)

private theorem ec53842_526_1_7900 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7902 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7904 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7918 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) ec53842_526_1_335 ec53842_526_1_1539 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1539) :=
  fun (s : Nat) ↦ ec53842_526_1_7902 s ec53842_526_1_335 ec53842_526_1_1539

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7937 :
    ∀ (s : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (ec53842_526_1_6523 s) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) y) (Nat.add k l) :=
  fun (s : Nat) ↦ ec53842_526_1_7884 s (ec53842_526_1_6523 s)

private theorem ec53842_526_1_8007 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1616 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8008 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1616 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8010 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8014 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1616 (ec53842_526_1_7965 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8016 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8017 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_133 ec53842_526_1_999 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)

private theorem ec53842_526_1_8018 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8019 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8021 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8022 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8023 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8024 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8026 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8046 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) ec53842_526_1_335 ec53842_526_1_1782 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1782) :=
  fun (s : Nat) ↦ ec53842_526_1_8018 s ec53842_526_1_335 ec53842_526_1_1782

private theorem ec53842_526_1_8051 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8054 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8055 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_703 (ec53842_526_1_8020 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8056 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8061 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8066 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8074 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8103 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6425 s p)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_80 (ec53842_526_1_6425 s p) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8112 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7892 s B hB)

private theorem ec53842_526_1_8171 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 → @LT.lt Real Real.instLT (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec53842_526_1_140 s) ec53842_526_1_1786 ec53842_526_1_505 (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) (ec53842_526_1_6460 s (nat_lit 10) ec53842_526_1_1638 (ec53842_526_1_6483 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6483 s))) (ec53842_526_1_6460 s (nat_lit 7) ec53842_526_1_335 (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6515 s) (ec53842_526_1_140 s) (ec53842_526_1_6515 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_140 s) ec53842_526_1_335 (ec53842_526_1_6515 s) ec53842_526_1_335 (ec53842_526_1_6515 s) (ec53842_526_1_6430 s) ec53842_526_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6515 s))) (ec53842_526_1_6430 s)))

private theorem ec53842_526_1_8173 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) ec53842_526_1_94 ec53842_526_1_1205 :=
  fun (s : Nat) ↦ ec53842_526_1_7305 s ec53842_526_1_94 (ec53842_526_1_6747 s) ec53842_526_1_1205 (ec53842_526_1_7897 s)

private theorem ec53842_526_1_8174 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_7318 s ec53842_526_1_94 (ec53842_526_1_6747 s) ec53842_526_1_1205 (ec53842_526_1_7897 s)

private theorem ec53842_526_1_8187 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7072 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s)

private theorem ec53842_526_1_8247 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_448 (ec53842_526_1_7349 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7636 s ec53842_526_1_448 (ec53842_526_1_6726 s) (ec53842_526_1_7349 s) (ec53842_526_1_7633 s)

private theorem ec53842_526_1_8263 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) :=
  fun (s : Nat) (B : Real) ↦ @Eq.trans Real (ec53842_526_1_6429 s B) (ec53842_526_1_6564 s B (ec53842_526_1_6586 s)) (ec53842_526_1_7148 s B) (OAI.NumberTheory.Transcendence.LoopD.hcap_def s B) (@ec53842_526_1_29 (ec53842_526_1_6564 s B) (ec53842_526_1_6855 s B) (@ec53842_526_1_170 (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) ec53842_526_1_634 (ec53842_526_1_7503 s B)) (ec53842_526_1_6586 s))

private theorem ec53842_526_1_8362 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) ec53842_526_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7284 s (nat_lit 1) ec53842_526_1_563 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8173 s)

private theorem ec53842_526_1_8561 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_939 (ec53842_526_1_7596 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s)

private theorem ec53842_526_1_8590 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_526_1_1167) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_1167 Bool.true (nat_lit 20971071) (ec53842_526_1_7133 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7052 s)) (ec53842_526_1_8187 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec53842_526_1_8593 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8595 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_2022 (ec53842_526_1_8588 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8597 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8598 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8599 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8602 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8603 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8604 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8605 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8606 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8607 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8608 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8615 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) ec53842_526_1_335 ec53842_526_1_2199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2199) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8599 s B ec53842_526_1_335 ec53842_526_1_2199

private theorem ec53842_526_1_8620 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_246 (ec53842_526_1_6980 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7636 s ec53842_526_1_246 (ec53842_526_1_6523 s) (ec53842_526_1_6980 s) (ec53842_526_1_8247 s)

private theorem ec53842_526_1_8622 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_612 ec53842_526_1_246) :=
  fun (s : Nat) ↦ ec53842_526_1_7631 s ec53842_526_1_246 (ec53842_526_1_6523 s) (ec53842_526_1_6980 s) (ec53842_526_1_8247 s)

private theorem ec53842_526_1_8632 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1276 (ec53842_526_1_7689 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)

private theorem ec53842_526_1_8634 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8636 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_2114 (ec53842_526_1_8627 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8637 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8638 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8639 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8641 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8642 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8643 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8644 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8645 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8646 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8647 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8651 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) ec53842_526_1_335 ec53842_526_1_2205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2205) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8643 s B ec53842_526_1_335 ec53842_526_1_2205

private theorem ec53842_526_1_8657 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6473 s)) (ec53842_526_1_6678 s) (ec53842_526_1_6798 s) (ec53842_526_1_1719 (ec53842_526_1_6473 s) ec53842_526_1_2556 (ec53842_526_1_6701 s) (ec53842_526_1_6798 s) ec53842_526_1_1711 (ec53842_526_1_6560 s) (ec53842_526_1_2134 (ec53842_526_1_6701 s) (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6701 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6473 s) ec53842_526_1_1638 (ec53842_526_1_6701 s) ec53842_526_1_2556 (ec53842_526_1_6798 s) (ec53842_526_1_6560 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6701 s) ec53842_526_1_335 (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6701 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6597 s)) (ec53842_526_1_6438 s)

private theorem ec53842_526_1_8664 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_1144 ec53842_526_1_1438) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7133 s ec53842_526_1_537 (ec53842_526_1_6814 s) ec53842_526_1_1144 ec53842_526_1_1438 (ec53842_526_1_7085 s ec53842_526_1_335 ec53842_526_1_1012 (nat_lit 2097152) (ec53842_526_1_7067 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s))) (ec53842_526_1_7072 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s))

private theorem ec53842_526_1_8680 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)

private theorem ec53842_526_1_8706 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_165 ec53842_526_1_960 :=
  fun (s : Nat) ↦ ec53842_526_1_7636 s ec53842_526_1_165 (ec53842_526_1_6694 s) ec53842_526_1_960 (ec53842_526_1_8620 s)

private theorem ec53842_526_1_8716 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8719 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8720 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) d t :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8721 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8722 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8723 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8724 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8725 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8726 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8729 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8730 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8732 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 ec53842_526_1_614) :=
  fun (s : Nat) ↦ ec53842_526_1_7735 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s)

private theorem ec53842_526_1_8733 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8734 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8736 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_614 (ec53842_526_1_7429 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s)

private theorem ec53842_526_1_8737 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1561 (ec53842_526_1_7893 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1561 (ec53842_526_1_6726 s) (ec53842_526_1_7893 s) (ec53842_526_1_8014 s)

private theorem ec53842_526_1_8770 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (ec53842_526_1_7557 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8054 s B ec53842_526_1_455 (ec53842_526_1_7557 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)

private theorem ec53842_526_1_8771 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_455 (ec53842_526_1_7702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_455 (ec53842_526_1_7557 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)

private theorem ec53842_526_1_8795 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_4918 Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_935 (ec53842_526_1_6990 s) ec53842_526_1_4918 ec53842_526_1_2433 (ec53842_526_1_6814 s) ec53842_526_1_2300 ec53842_526_1_1406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7052 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1211 ec53842_526_1_1424 (ec53842_526_1_7072 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (ec53842_526_1_7081 s ec53842_526_1_1638 ec53842_526_1_1286 (nat_lit 64) (ec53842_526_1_7072 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)))) (ec53842_526_1_7067 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8798 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_612 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7631 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1204090116336170658072626156)) (ec53842_526_1_8706 s)

private theorem ec53842_526_1_8866 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1158 (ec53842_526_1_7574 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s)

private theorem ec53842_526_1_8907 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_407 (ec53842_526_1_7020 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)

private theorem ec53842_526_1_8962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_293 ec53842_526_1_2731 :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)

private theorem ec53842_526_1_8964 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) (Nat.add ec53842_526_1_1767 ec53842_526_1_953) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7277 s) (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_1767 ec53842_526_1_953 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_7277 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_1200 ec53842_526_1_726 (ec53842_526_1_7318 s ec53842_526_1_186 (ec53842_526_1_6607 s) (ec53842_526_1_6937 s) (ec53842_526_1_7320 s)) (ec53842_526_1_7318 s (nat_lit 1) ec53842_526_1_563 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8173 s))) (ec53842_526_1_7284 s ec53842_526_1_94 (ec53842_526_1_6747 s) ec53842_526_1_1205 (ec53842_526_1_7897 s)) (ec53842_526_1_6684 s)

private theorem ec53842_526_1_8965 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1616 ec53842_526_1_1400) :=
  fun (s : Nat) ↦ ec53842_526_1_8008 s ec53842_526_1_1400 (ec53842_526_1_6523 s) (ec53842_526_1_7781 s) (ec53842_526_1_8737 s)

private theorem ec53842_526_1_8966 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1400 (ec53842_526_1_7781 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1400 (ec53842_526_1_6523 s) (ec53842_526_1_7781 s) (ec53842_526_1_8737 s)

private theorem ec53842_526_1_8968 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 ec53842_526_1_872) :=
  fun (s : Nat) ↦ ec53842_526_1_7875 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s)

private theorem ec53842_526_1_8970 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_872 (ec53842_526_1_7386 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s)

private theorem ec53842_526_1_8973 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3596 (ec53842_526_1_8969 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8976 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8977 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8978 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8981 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8982 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8983 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8985 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8986 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8987 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8988 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8989 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8990 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_203 (ec53842_526_1_7606 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_203 (ec53842_526_1_6750 s B) (ec53842_526_1_7606 s B) (ec53842_526_1_8771 s B)

private theorem ec53842_526_1_8991 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8993 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_9007 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) ec53842_526_1_335 ec53842_526_1_3735 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3735) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8986 s p ec53842_526_1_335 ec53842_526_1_3735

private theorem ec53842_526_1_9025 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_19 ec53842_526_1_890 :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s)

private theorem ec53842_526_1_9032 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_3446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_3535 ec53842_526_1_3446) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_3535 ec53842_526_1_3446 Bool.true Bool.true (ec53842_526_1_7110 s ec53842_526_1_1514 ec53842_526_1_2568 Bool.false Bool.true (ec53842_526_1_7098 s ec53842_526_1_1349 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7052 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1140 (nat_lit 0) (ec53842_526_1_7067 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7052 s)) ec53842_526_1_1048)) (ec53842_526_1_7098 s ec53842_526_1_2400 Bool.true (nat_lit 63) (ec53842_526_1_7133 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1444 ec53842_526_1_1222 (ec53842_526_1_7085 s ec53842_526_1_1638 ec53842_526_1_1274 (nat_lit 10) (ec53842_526_1_7067 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s))) (ec53842_526_1_7081 s ec53842_526_1_335 ec53842_526_1_918 (nat_lit 7) (ec53842_526_1_8187 s)) ec53842_526_1_6331)))

private theorem ec53842_526_1_9043 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_718 (ec53842_526_1_7195 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)

private theorem ec53842_526_1_9047 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1964 (ec53842_526_1_8555 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B)

private theorem ec53842_526_1_9049 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7735 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200)) (ec53842_526_1_9025 s)

private theorem ec53842_526_1_9057 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1256 (ec53842_526_1_7666 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1256 (ec53842_526_1_6687 s) (ec53842_526_1_7666 s) (ec53842_526_1_8966 s)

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

private theorem ec53842_526_1_9115 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1142 (ec53842_526_1_7505 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1142 (ec53842_526_1_6694 s) (ec53842_526_1_7505 s) (ec53842_526_1_9057 s)

private theorem ec53842_526_1_9127 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_75 ec53842_526_1_1000 :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s)

private theorem ec53842_526_1_9129 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2985 (ec53842_526_1_8685 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst)

private theorem ec53842_526_1_9135 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_923 (ec53842_526_1_7106 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_923 (ec53842_526_1_6753 s) (ec53842_526_1_7106 s) (ec53842_526_1_9115 s)

private theorem ec53842_526_1_9139 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7875 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100)) (ec53842_526_1_9127 s)

private theorem ec53842_526_1_9149 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1801 (ec53842_526_1_8527 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)

private theorem ec53842_526_1_9159 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_729 ec53842_526_1_4591 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_729 (ec53842_526_1_6868 s) ec53842_526_1_4591 (ec53842_526_1_9135 s)

private theorem ec53842_526_1_9172 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1807 (ec53842_526_1_8548 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1807 (ec53842_526_1_7287 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B)

private theorem ec53842_526_1_9180 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_419 ec53842_526_1_3533 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_419 ec53842_526_1_1804 ec53842_526_1_3533 (ec53842_526_1_9159 s)

private theorem ec53842_526_1_9191 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_287 ec53842_526_1_1840 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_287 ec53842_526_1_1638 ec53842_526_1_1840 (ec53842_526_1_9180 s)

private theorem ec53842_526_1_9211 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_125 ec53842_526_1_879 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_125 ec53842_526_1_513 ec53842_526_1_879 (ec53842_526_1_9191 s)

private theorem ec53842_526_1_9213 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1638) (Nat.mul (nat_lit 1) ec53842_526_1_2109) :=
  fun (s : Nat) ↦ ec53842_526_1_8018 s ec53842_526_1_1638 ec53842_526_1_2109 (nat_lit 1) (ec53842_526_1_8008 s ec53842_526_1_287 ec53842_526_1_1638 ec53842_526_1_1840 (ec53842_526_1_9180 s))

private theorem ec53842_526_1_9217 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1647 (ec53842_526_1_8368 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1647 (ec53842_526_1_6680 s B) (ec53842_526_1_8368 s B) (ec53842_526_1_9149 s B)

private theorem ec53842_526_1_9227 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2862 (ec53842_526_1_8676 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)

private theorem ec53842_526_1_9232 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3548 (ec53842_526_1_8959 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p) (ec53842_526_1_8973 s p)

private theorem ec53842_526_1_9237 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1616 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8008 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1148479528633897716033127401600)) (ec53842_526_1_9211 s)

private theorem ec53842_526_1_9246 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1626 (ec53842_526_1_8393 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)

private theorem ec53842_526_1_9256 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6889 s (ec53842_526_1_6782 s (ec53842_526_1_7398 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_7008 s (ec53842_526_1_6910 s (ec53842_526_1_6767 s (ec53842_526_1_7398 s genericMarker)))))) (ec53842_526_1_8590 s)))))

private theorem ec53842_526_1_9261 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6869 s (ec53842_526_1_6824 s (ec53842_526_1_7523 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_6984 s (ec53842_526_1_6975 s (ec53842_526_1_6843 s (ec53842_526_1_7523 s genericMarker)))))) (ec53842_526_1_8590 s)))))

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

private theorem ec53842_526_1_9382 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3497 (ec53842_526_1_8933 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p) (ec53842_526_1_9232 s p)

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

private theorem ec53842_526_1_9466 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_3417) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p) (ec53842_526_1_9382 s p)

private theorem ec53842_526_1_9467 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3417 (ec53842_526_1_8925 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p) (ec53842_526_1_9382 s p)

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

private theorem ec53842_526_1_9521 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3303 (ec53842_526_1_8917 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p) (ec53842_526_1_9467 s p)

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

private theorem ec53842_526_1_9545 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3237 (ec53842_526_1_8910 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p) (ec53842_526_1_9521 s p)

private theorem ec53842_526_1_9550 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1748 (ec53842_526_1_8102 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst)

private theorem ec53842_526_1_9560 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1687 (ec53842_526_1_8025 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst)

private theorem ec53842_526_1_9561 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 ec53842_526_1_1687) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst)

private theorem ec53842_526_1_9571 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3126 (ec53842_526_1_8864 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p) (ec53842_526_1_9545 s p)

private theorem ec53842_526_1_9573 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1534 (ec53842_526_1_7861 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1534 (ec53842_526_1_7090 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)

private theorem ec53842_526_1_9584 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1497 (ec53842_526_1_7798 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)

private theorem ec53842_526_1_9593 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1327 (ec53842_526_1_7718 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst)

private theorem ec53842_526_1_9594 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2970 (ec53842_526_1_8860 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p) (ec53842_526_1_9571 s p)

private theorem ec53842_526_1_9601 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1098 (ec53842_526_1_7685 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst)

private theorem ec53842_526_1_9610 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_814 (ec53842_526_1_7628 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst)

private theorem ec53842_526_1_9614 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2868 (ec53842_526_1_8785 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p) (ec53842_526_1_9594 s p)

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

private theorem ec53842_526_1_9636 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2721 (ec53842_526_1_8775 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p) (ec53842_526_1_9614 s p)

private theorem ec53842_526_1_9638 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_305 (ec53842_526_1_7086 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)

private theorem ec53842_526_1_9645 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_32 ec53842_526_1_870 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)

private theorem ec53842_526_1_9651 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 (nat_lit 1)) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304)) (ec53842_526_1_9645 s b inst)

private theorem ec53842_526_1_9658 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2639 (ec53842_526_1_8712 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p) (ec53842_526_1_9636 s p)

private theorem ec53842_526_1_9660 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3187) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8723 s b inst ec53842_526_1_335 ec53842_526_1_3187 (nat_lit 1048576) (ec53842_526_1_9651 s b inst)

private theorem ec53842_526_1_9677 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2477 (ec53842_526_1_8703 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2477 (ec53842_526_1_6497 s) (ec53842_526_1_8703 s p) (ec53842_526_1_9658 s p)

private theorem ec53842_526_1_9693 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2315 (ec53842_526_1_8675 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2315 (ec53842_526_1_6956 s p) (ec53842_526_1_8675 s p) (ec53842_526_1_9677 s p)

private theorem ec53842_526_1_9703 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2216 (ec53842_526_1_8661 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2216 (ec53842_526_1_6544 s) (ec53842_526_1_8661 s p) (ec53842_526_1_9693 s p)

private theorem ec53842_526_1_9704 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_6544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_2216) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_2216 (ec53842_526_1_6544 s) (ec53842_526_1_8661 s p) (ec53842_526_1_9693 s p)

private theorem ec53842_526_1_9713 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2027 (ec53842_526_1_8609 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2027 (ec53842_526_1_7353 s p) (ec53842_526_1_8609 s p) (ec53842_526_1_9703 s p)

private theorem ec53842_526_1_9716 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1923 (ec53842_526_1_8552 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1923 (ec53842_526_1_7080 s p) (ec53842_526_1_8552 s p) (ec53842_526_1_9713 s p)

private theorem ec53842_526_1_9720 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1740 (ec53842_526_1_8196 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1740 (ec53842_526_1_7627 s p) (ec53842_526_1_8196 s p) (ec53842_526_1_9716 s p)

private theorem ec53842_526_1_9723 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1654 (ec53842_526_1_8128 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1654 (ec53842_526_1_6593 s) (ec53842_526_1_8128 s p) (ec53842_526_1_9720 s p)

private theorem ec53842_526_1_9727 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1592 (ec53842_526_1_7980 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1592 (ec53842_526_1_6826 s) (ec53842_526_1_7980 s p) (ec53842_526_1_9723 s p)

private theorem ec53842_526_1_9730 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1407 (ec53842_526_1_7909 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1407 (ec53842_526_1_6726 s) (ec53842_526_1_7909 s p) (ec53842_526_1_9727 s p)

private theorem ec53842_526_1_9735 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1307 (ec53842_526_1_7795 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1307 (ec53842_526_1_6523 s) (ec53842_526_1_7795 s p) (ec53842_526_1_9730 s p)

private theorem ec53842_526_1_9738 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1169 (ec53842_526_1_7665 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1169 (ec53842_526_1_6789 s) (ec53842_526_1_7665 s p) (ec53842_526_1_9735 s p)

private theorem ec53842_526_1_9742 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_993 (ec53842_526_1_7492 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_993 (ec53842_526_1_6753 s) (ec53842_526_1_7492 s p) (ec53842_526_1_9738 s p)

private theorem ec53842_526_1_9781 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (ec53842_526_1_6868 s) ec53842_526_1_4955 → @Eq Real (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4069 ec53842_526_1_4955) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6753 s) (ec53842_526_1_6868 s) ec53842_526_1_4069 ec53842_526_1_4955 (ec53842_526_1_8977 s p ec53842_526_1_993 (ec53842_526_1_6753 s) (ec53842_526_1_7492 s p) (ec53842_526_1_9738 s p))

private theorem ec53842_526_1_9782 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7084 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_714) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_714 (ec53842_526_1_7084 s p) (ec53842_526_1_6654 s) (ec53842_526_1_9742 s p)

private theorem ec53842_526_1_9783 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_714) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_714 (ec53842_526_1_7084 s p) (ec53842_526_1_6654 s) (ec53842_526_1_9742 s p)

private theorem ec53842_526_1_9784 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_714 (ec53842_526_1_6654 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_714 (ec53842_526_1_7084 s p) (ec53842_526_1_6654 s) (ec53842_526_1_9742 s p)

private theorem ec53842_526_1_9786 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real ec53842_526_1_1696 ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3229 ec53842_526_1_3489) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8725 s b inst ec53842_526_1_335 ec53842_526_1_1696 ec53842_526_1_3229 ec53842_526_1_3489 (ec53842_526_1_8721 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304)) (ec53842_526_1_9645 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst) (ec53842_526_1_9620 s b inst))

private theorem ec53842_526_1_9787 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3229 ec53842_526_1_3489) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9786 s b inst ec53842_526_1_2445

private theorem ec53842_526_1_9811 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 285768104748348472614727973933)) ec53842_526_1_4824) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_4824 Bool.false (nat_lit 285768104748348472614727973933) (ec53842_526_1_9787 s b inst)

private theorem ec53842_526_1_9818 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_373) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_373 (ec53842_526_1_140 s) ec53842_526_1_3516 (ec53842_526_1_9784 s p)

private theorem ec53842_526_1_9819 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_373 ec53842_526_1_3516 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_373 (ec53842_526_1_140 s) ec53842_526_1_3516 (ec53842_526_1_9784 s p)

private theorem ec53842_526_1_9820 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_373) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_373 (ec53842_526_1_140 s) ec53842_526_1_3516 (ec53842_526_1_9784 s p)

private theorem ec53842_526_1_9822 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) ec53842_526_1_5678 → @Eq Real (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4046 ec53842_526_1_5678) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) ec53842_526_1_4046 ec53842_526_1_5678 (ec53842_526_1_9782 s p)

private theorem ec53842_526_1_9828 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5433 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4847 ec53842_526_1_5433) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_4847 ec53842_526_1_5433 Bool.false Bool.false (ec53842_526_1_9811 s b inst)

private theorem ec53842_526_1_9832 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) (Nat.add ec53842_526_1_4687 ec53842_526_1_4795) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p) ec53842_526_1_4687 ec53842_526_1_4795 (ec53842_526_1_8978 s p ec53842_526_1_2477 (ec53842_526_1_6497 s) (ec53842_526_1_8703 s p) (ec53842_526_1_9658 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p) (ec53842_526_1_9594 s p))

private theorem ec53842_526_1_9837 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_4779 ec53842_526_1_5841) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_4779 ec53842_526_1_5841 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_4741 Bool.false (nat_lit 3276799) (ec53842_526_1_8606 s B (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2760 ec53842_526_1_3578 (ec53842_526_1_8604 s B (ec53842_526_1_6523 s) ec53842_526_1_2603 (nat_lit 30000) (ec53842_526_1_8597 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B))) (ec53842_526_1_8593 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B)) (ec53842_526_1_6959 s))) (ec53842_526_1_8603 s B ec53842_526_1_4637 ec53842_526_1_5349 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_4573 Bool.false (nat_lit 99) (ec53842_526_1_8605 s B (ec53842_526_1_6510 s) (ec53842_526_1_6500 s) ec53842_526_1_3463 ec53842_526_1_2339 (ec53842_526_1_8597 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)) (ec53842_526_1_8593 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B)) (ec53842_526_1_6620 s))) (ec53842_526_1_8608 s B ec53842_526_1_5322 Bool.true (nat_lit 49) (ec53842_526_1_8602 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6650 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6502 s) ec53842_526_1_512) ec53842_526_1_3656 ec53842_526_1_4437 (ec53842_526_1_8604 s B (ec53842_526_1_6650 s) ec53842_526_1_3553 (nat_lit 65536) (ec53842_526_1_8597 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B))) (ec53842_526_1_8607 s B (ec53842_526_1_6502 s) ec53842_526_1_512 ec53842_526_1_3339 ec53842_526_1_2415 (ec53842_526_1_9284 s B) (ec53842_526_1_9525 s B)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6502 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 15000))).1))))

private theorem ec53842_526_1_9844 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6687 s) (ec53842_526_1_6738 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4259 ec53842_526_1_5013) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6738 s) (ec53842_526_1_6687 s) ec53842_526_1_4259 ec53842_526_1_5013 (ec53842_526_1_8985 s p (ec53842_526_1_6523 s) ec53842_526_1_4220 (nat_lit 5000) (ec53842_526_1_8977 s p ec53842_526_1_1307 (ec53842_526_1_6523 s) (ec53842_526_1_7795 s p) (ec53842_526_1_9730 s p))) (ec53842_526_1_8978 s p ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p) (ec53842_526_1_8973 s p))

private theorem ec53842_526_1_9845 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4259 ec53842_526_1_5013) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9844 s p (ec53842_526_1_6961 s)

private theorem ec53842_526_1_9846 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_2557 ec53842_526_1_5540) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_2557 ec53842_526_1_5540 Bool.true Bool.true (ec53842_526_1_8608 s B ec53842_526_1_2395 Bool.true (nat_lit 118842243771396506287236710347571129) (ec53842_526_1_8602 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8596 s B)) (ec53842_526_1_9519 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8603 s B ec53842_526_1_4072 ec53842_526_1_4782 Bool.true Bool.false (ec53842_526_1_8602 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2675 ec53842_526_1_2413 (ec53842_526_1_8604 s B ec53842_526_1_1638 ec53842_526_1_2501 (nat_lit 100) (ec53842_526_1_8597 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B))) (ec53842_526_1_8615 s B (nat_lit 70) (ec53842_526_1_9519 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec53842_526_1_8608 s B ec53842_526_1_4743 Bool.false (nat_lit 99) (ec53842_526_1_8606 s B (ec53842_526_1_6502 s) (ec53842_526_1_6779 s) ec53842_526_1_3293 ec53842_526_1_3101 (ec53842_526_1_8597 s B ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B) (ec53842_526_1_9217 s B)) (ec53842_526_1_8593 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)) (ec53842_526_1_6618 s))))

private theorem ec53842_526_1_9853 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_241 ec53842_526_1_1862 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_241 ec53842_526_1_1638 ec53842_526_1_1862 (ec53842_526_1_9819 s p)

private theorem ec53842_526_1_9854 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_241 ec53842_526_1_1638 ec53842_526_1_1862 (ec53842_526_1_9819 s p)

private theorem ec53842_526_1_9855 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_241 ec53842_526_1_1638 ec53842_526_1_1862 (ec53842_526_1_9819 s p)

private theorem ec53842_526_1_9856 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec53842_526_1_140 s)) (Nat.mul (nat_lit 7) ec53842_526_1_3948) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8986 s p (ec53842_526_1_140 s) ec53842_526_1_3948 (nat_lit 7) (ec53842_526_1_9818 s p)

private theorem ec53842_526_1_9861 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) ec53842_526_1_6062 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5732 ec53842_526_1_6062) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_5732 ec53842_526_1_6062 Bool.true Bool.true (ec53842_526_1_9846 s B)

private theorem ec53842_526_1_9885 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5668) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5668 Bool.false (nat_lit 4915199) (ec53842_526_1_9845 s p)

private theorem ec53842_526_1_9886 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_4940 ec53842_526_1_5469) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_4940 ec53842_526_1_5469 Bool.false Bool.false (ec53842_526_1_8641 s B ec53842_526_1_4893 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_6791 s) (ec53842_526_1_6479 s) ec53842_526_1_3412 ec53842_526_1_3589 (ec53842_526_1_8637 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)) (ec53842_526_1_9066 s B) (ec53842_526_1_6566 s).2)) (ec53842_526_1_8647 s B ec53842_526_1_4482 ec53842_526_1_4252 Bool.false Bool.false (ec53842_526_1_8641 s B ec53842_526_1_4382 Bool.false (nat_lit 6553599) (ec53842_526_1_8642 s B (ec53842_526_1_6673 s) (ec53842_526_1_6712 s) ec53842_526_1_3069 ec53842_526_1_2494 (ec53842_526_1_8645 s B (ec53842_526_1_6523 s) ec53842_526_1_2966 (nat_lit 10) (ec53842_526_1_8637 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B))) (ec53842_526_1_8638 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B)) (ec53842_526_1_6966 s))) (ec53842_526_1_8641 s B ec53842_526_1_4141 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_6837 s) (ec53842_526_1_6821 s) ec53842_526_1_2318 ec53842_526_1_2750 (ec53842_526_1_8637 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B)) (ec53842_526_1_8637 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)) (ec53842_526_1_6809 s))))

private theorem ec53842_526_1_9889 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6956 s p) (ec53842_526_1_6922 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4792 ec53842_526_1_4648) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6922 s p) (ec53842_526_1_6956 s p) ec53842_526_1_4792 ec53842_526_1_4648 (ec53842_526_1_8977 s p ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p) (ec53842_526_1_9594 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2315 (ec53842_526_1_6956 s p) (ec53842_526_1_8675 s p) (ec53842_526_1_9677 s p))

private theorem ec53842_526_1_9893 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4792 ec53842_526_1_4648) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9889 s p (ec53842_526_1_7512 s p)

private theorem ec53842_526_1_9894 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6497 s) (ec53842_526_1_6483 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4701 ec53842_526_1_4769) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_6497 s) (ec53842_526_1_6483 s) ec53842_526_1_4701 ec53842_526_1_4769 (ec53842_526_1_8977 s p ec53842_526_1_2477 (ec53842_526_1_6497 s) (ec53842_526_1_8703 s p) (ec53842_526_1_9658 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p) (ec53842_526_1_9614 s p))

private theorem ec53842_526_1_9895 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_161 ec53842_526_1_951 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_161 ec53842_526_1_513 ec53842_526_1_951 (ec53842_526_1_9853 s p)

private theorem ec53842_526_1_9896 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) ec53842_526_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_161) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_161 ec53842_526_1_513 ec53842_526_1_951 (ec53842_526_1_9853 s p)

private theorem ec53842_526_1_9897 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_161) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_161 ec53842_526_1_513 ec53842_526_1_951 (ec53842_526_1_9853 s p)

private theorem ec53842_526_1_9898 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_526_1_1638)) (Nat.mul (nat_lit 100) ec53842_526_1_3902) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8985 s p ec53842_526_1_1638 ec53842_526_1_3902 (nat_lit 100) (ec53842_526_1_9854 s p)

private theorem ec53842_526_1_9899 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1638) (Nat.mul (nat_lit 1) ec53842_526_1_3890) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8986 s p ec53842_526_1_1638 ec53842_526_1_3890 (nat_lit 1) (ec53842_526_1_9855 s p)

private theorem ec53842_526_1_9900 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4701 ec53842_526_1_4769) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9894 s p (ec53842_526_1_6622 s)

private theorem ec53842_526_1_9921 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5686 ec53842_526_1_5427) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5686 ec53842_526_1_5427 Bool.false Bool.false (ec53842_526_1_9885 s p)

private theorem ec53842_526_1_9924 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5663) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5663 Bool.false (nat_lit 499) (ec53842_526_1_9893 s p)

private theorem ec53842_526_1_9925 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118842243771396506396758474870001600)) (ec53842_526_1_9895 s p)

private theorem ec53842_526_1_9926 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118842243771396506396758474870001600)) (ec53842_526_1_9895 s p)

private theorem ec53842_526_1_9927 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) ec53842_526_1_3341 ec53842_526_1_5534 → @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3821 ec53842_526_1_5534) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_3821 ec53842_526_1_5534 (ec53842_526_1_9897 s p)

private theorem ec53842_526_1_9928 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5665) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5665 Bool.false (nat_lit 499) (ec53842_526_1_9900 s p)

private theorem ec53842_526_1_9929 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) ec53842_526_1_569 ec53842_526_1_3839 → @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3984 ec53842_526_1_3839) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3984 ec53842_526_1_3839 (ec53842_526_1_9898 s p)

private theorem ec53842_526_1_9957 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5174 ec53842_526_1_5289) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_5174 ec53842_526_1_5289 Bool.true Bool.false (ec53842_526_1_8641 s B ec53842_526_1_5139 Bool.true (nat_lit 65535999) (ec53842_526_1_8639 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3174 ec53842_526_1_4283 (ec53842_526_1_8645 s B (ec53842_526_1_6726 s) ec53842_526_1_3115 (nat_lit 65536) (ec53842_526_1_8637 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B))) (ec53842_526_1_8644 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3034 ec53842_526_1_2303 (ec53842_526_1_8638 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B)) (ec53842_526_1_9532 s B)) (ec53842_526_1_7727 s genericMarker))) (ec53842_526_1_8641 s B ec53842_526_1_5258 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_7287 s B) (ec53842_526_1_7385 s B) ec53842_526_1_3486 ec53842_526_1_4385 (ec53842_526_1_8637 s B ec53842_526_1_1807 (ec53842_526_1_7287 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B)) (ec53842_526_1_8644 s B (ec53842_526_1_6930 s B) (ec53842_526_1_6837 s) ec53842_526_1_3224 ec53842_526_1_2351 (ec53842_526_1_8638 s B ec53842_526_1_1501 (ec53842_526_1_6930 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)) (ec53842_526_1_8638 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B))) (ec53842_526_1_8112 s B hB)))

private theorem ec53842_526_1_9964 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4069 ec53842_526_1_4955) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9781 s p (ec53842_526_1_8978 s p ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p) (ec53842_526_1_9232 s p))

private theorem ec53842_526_1_9970 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5685 ec53842_526_1_6139) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5685 ec53842_526_1_6139 Bool.false Bool.false (ec53842_526_1_9924 s p)

private theorem ec53842_526_1_9971 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3826) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3826 (ec53842_526_1_8988 s p) (ec53842_526_1_9896 s p)

private theorem ec53842_526_1_9972 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3826) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9971 s p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_9973 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_526_1_335) (Nat.mul (nat_lit 70) ec53842_526_1_3735) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9007 s p (nat_lit 70) (ec53842_526_1_9925 s p)

private theorem ec53842_526_1_9974 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3735) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9007 s p (nat_lit 1048576) (ec53842_526_1_9925 s p)

private theorem ec53842_526_1_9975 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_526_1_335)) (Nat.mul (nat_lit 18446744073709551616) ec53842_526_1_3777) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8985 s p ec53842_526_1_335 ec53842_526_1_3777 (nat_lit 18446744073709551616) (ec53842_526_1_9926 s p)

private theorem ec53842_526_1_9977 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5681 ec53842_526_1_5722) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5681 ec53842_526_1_5722 Bool.false Bool.false (ec53842_526_1_9928 s p)

private theorem ec53842_526_1_9980 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5307 ec53842_526_1_5057) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8603 s B ec53842_526_1_5307 ec53842_526_1_5057 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_5285 Bool.false (nat_lit 99) (ec53842_526_1_8606 s B (ec53842_526_1_7070 s B) (ec53842_526_1_6930 s B) ec53842_526_1_4694 ec53842_526_1_2988 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8596 s B) (ec53842_526_1_6779 s) (ec53842_526_1_6445 B) ec53842_526_1_3107 ec53842_526_1_3223 (ec53842_526_1_8597 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)) (ec53842_526_1_8597 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B))) (ec53842_526_1_8593 s B ec53842_526_1_1192 (ec53842_526_1_6930 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)) (ec53842_526_1_7669 s B hB))) (ec53842_526_1_8608 s B ec53842_526_1_5016 Bool.true (nat_lit 98303999999) (ec53842_526_1_8602 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2973 ec53842_526_1_4111 (ec53842_526_1_8604 s B (ec53842_526_1_6726 s) ec53842_526_1_2864 (nat_lit 65536) (ec53842_526_1_8597 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B))) (ec53842_526_1_8607 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2658 ec53842_526_1_2415 (ec53842_526_1_8593 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B)) (ec53842_526_1_9525 s B)) (ec53842_526_1_7727 s genericMarker)))

private theorem ec53842_526_1_9989 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4069 ec53842_526_1_4955) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9964 s p (ec53842_526_1_8680 s)

private theorem ec53842_526_1_10003 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3735) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3735 (ec53842_526_1_8988 s p) (ec53842_526_1_9925 s p)

private theorem ec53842_526_1_10004 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3735) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10003 s p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53842_526_1_10005 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_3905) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_3905 Bool.false (nat_lit 4915199) (ec53842_526_1_9972 s p)

private theorem ec53842_526_1_10006 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (ec53842_526_1_6726 s) ec53842_526_1_4274 → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3867 ec53842_526_1_4274) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3867 ec53842_526_1_4274 (ec53842_526_1_9975 s p)

private theorem ec53842_526_1_10008 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4197 ec53842_526_1_5091) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8733 s b inst (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) ec53842_526_1_4197 ec53842_526_1_5091 (ec53842_526_1_8722 s b inst (ec53842_526_1_6866 s) ec53842_526_1_4170 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6647 s) ec53842_526_1_512 ec53842_526_1_4112 ec53842_526_1_3334 (ec53842_526_1_8716 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst)) (ec53842_526_1_9660 s b inst))

private theorem ec53842_526_1_10020 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4197 ec53842_526_1_5091) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10008 s b inst (ec53842_526_1_6957 s (ec53842_526_1_6831 s (ec53842_526_1_1420 (ec53842_526_1_6647 s) ec53842_526_1_6332 (ec53842_526_1_1396 (nat_lit 1) (ec53842_526_1_6647 s) (ec53842_526_1_7525 s genericMarker)))))

private theorem ec53842_526_1_10027 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5627) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5627 Bool.false (nat_lit 4915199) (ec53842_526_1_9989 s p)

private theorem ec53842_526_1_10039 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 544258255740731391)) ec53842_526_1_5692) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5692 Bool.true (nat_lit 544258255740731391) (ec53842_526_1_10020 s genericMarker b inst)

private theorem ec53842_526_1_10045 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 29710560942849126571809177517916159)) ec53842_526_1_3861) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_3861 Bool.true (nat_lit 29710560942849126571809177517916159) (ec53842_526_1_10004 s p)

private theorem ec53842_526_1_10086 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6155 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5643 ec53842_526_1_6155) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5643 ec53842_526_1_6155 Bool.false Bool.true (ec53842_526_1_10027 s p)

private theorem ec53842_526_1_10089 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6789 s) (ec53842_526_1_6659 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4898 ec53842_526_1_4147) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6659 s) (ec53842_526_1_6789 s) ec53842_526_1_4898 ec53842_526_1_4147 (ec53842_526_1_8977 s p ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p) (ec53842_526_1_9467 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1169 (ec53842_526_1_6789 s) (ec53842_526_1_7665 s p) (ec53842_526_1_9735 s p))

private theorem ec53842_526_1_10091 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4898 ec53842_526_1_4147) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10089 s p (ec53842_526_1_7222 s)

private theorem ec53842_526_1_10096 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4161 ec53842_526_1_5078) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8733 s b inst (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_4161 ec53842_526_1_5078 (ec53842_526_1_8722 s b inst (ec53842_526_1_6647 s) ec53842_526_1_4091 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_4057 ec53842_526_1_3334 (ec53842_526_1_9561 s b inst) (ec53842_526_1_9660 s b inst))

private theorem ec53842_526_1_10100 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4161 ec53842_526_1_5078) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10096 s b inst (ec53842_526_1_6758 s (ec53842_526_1_6709 s (ec53842_526_1_1420 (ec53842_526_1_6522 s) ec53842_526_1_6332 (ec53842_526_1_1396 (nat_lit 2) (ec53842_526_1_6522 s) (ec53842_526_1_7329 s genericMarker)))))

private theorem ec53842_526_1_10105 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_4008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3941 ec53842_526_1_4008) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_3941 ec53842_526_1_4008 Bool.true Bool.false (ec53842_526_1_10045 s p)

private theorem ec53842_526_1_10116 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 8304721919871)) ec53842_526_1_5666) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5666 Bool.true (nat_lit 8304721919871) (ec53842_526_1_10100 s genericMarker b inst)

private theorem ec53842_526_1_10118 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5611) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5611 Bool.false (nat_lit 499) (ec53842_526_1_10091 s p)

private theorem ec53842_526_1_10131 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5704 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5684 ec53842_526_1_5704) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5684 ec53842_526_1_5704 Bool.true Bool.true (ec53842_526_1_10116 s genericMarker b inst)

private theorem ec53842_526_1_10136 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7353 s p) (ec53842_526_1_7359 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4564 ec53842_526_1_4733) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7353 s p) (ec53842_526_1_7359 s p) ec53842_526_1_4564 ec53842_526_1_4733 (ec53842_526_1_8977 s p ec53842_526_1_2027 (ec53842_526_1_7353 s p) (ec53842_526_1_8609 s p) (ec53842_526_1_9703 s p)) (ec53842_526_1_8977 s p ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p) (ec53842_526_1_9636 s p))

private theorem ec53842_526_1_10138 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4564 ec53842_526_1_4733) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10136 s p (ec53842_526_1_7324 s p)

private theorem ec53842_526_1_10140 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_6789 s) (ec53842_526_1_6932 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4126 ec53842_526_1_4850) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8979 s p) (ec53842_526_1_6789 s) (ec53842_526_1_6932 s) ec53842_526_1_4126 ec53842_526_1_4850 (ec53842_526_1_8977 s p ec53842_526_1_1169 (ec53842_526_1_6789 s) (ec53842_526_1_7665 s p) (ec53842_526_1_9735 s p)) (ec53842_526_1_8978 s p ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p) (ec53842_526_1_9521 s p))

private theorem ec53842_526_1_10144 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5629 ec53842_526_1_5792) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5629 ec53842_526_1_5792 Bool.false Bool.false (ec53842_526_1_10118 s p)

private theorem ec53842_526_1_10153 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5628) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5628 Bool.false (nat_lit 499) (ec53842_526_1_10138 s p)

private theorem ec53842_526_1_10163 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7346 s p) (ec53842_526_1_7430 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5699 ec53842_526_1_4841) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_7430 s p) (ec53842_526_1_7346 s p) ec53842_526_1_5699 ec53842_526_1_4841 (ec53842_526_1_8983 s p (ec53842_526_1_6956 s p) (ec53842_526_1_6932 s) ec53842_526_1_4658 ec53842_526_1_4855 (ec53842_526_1_8977 s p ec53842_526_1_2315 (ec53842_526_1_6956 s p) (ec53842_526_1_8675 s p) (ec53842_526_1_9677 s p)) (ec53842_526_1_8977 s p ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p) (ec53842_526_1_9521 s p))) (ec53842_526_1_8978 s p ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p) (ec53842_526_1_9545 s p))

private theorem ec53842_526_1_10170 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5372 ec53842_526_1_6066) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5372 ec53842_526_1_6066 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5358 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_7090 s b inst) (ec53842_526_1_7170 s b inst) ec53842_526_1_3977 ec53842_526_1_4313 (ec53842_526_1_8721 s b inst ec53842_526_1_1534 (ec53842_526_1_7090 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2414 (ec53842_526_1_7170 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6981 s b inst) (ec53842_526_1_7053 s b inst) (ec53842_526_1_6938 s b inst)))) (ec53842_526_1_8724 s b inst ec53842_526_1_5489 ec53842_526_1_5563 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5470 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6707 s) (ec53842_526_1_6794 s) ec53842_526_1_4449 ec53842_526_1_4285 (ec53842_526_1_8721 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)) (ec53842_526_1_9509 s b inst) (ec53842_526_1_7256 s))) (ec53842_526_1_8726 s b inst ec53842_526_1_5530 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6469 s) (ec53842_526_1_6707 s) ec53842_526_1_4520 ec53842_526_1_4444 (ec53842_526_1_8721 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)) (ec53842_526_1_6621 s))))

private theorem ec53842_526_1_10176 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4126 ec53842_526_1_4850) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10140 s p (ec53842_526_1_7854 s (ec53842_526_1_656 (ec53842_526_1_7220 s) (Nat.add ec53842_526_1_2657 ec53842_526_1_829) (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) ec53842_526_1_1202 ec53842_526_1_877 (ec53842_526_1_7898 s) (ec53842_526_1_8174 s) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_526_1_7361 s ec53842_526_1_2657 ec53842_526_1_829 Bool.false Bool.false (ec53842_526_1_8964 s) (ec53842_526_1_7354 s ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_689 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_7277 s) ec53842_526_1_563 ec53842_526_1_689 (ec53842_526_1_8362 s)) (ec53842_526_1_7339 s) ec53842_526_1_6295))))

private theorem ec53842_526_1_10179 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6189 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6195 ec53842_526_1_6189) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6195 ec53842_526_1_6189 Bool.false Bool.false (ec53842_526_1_10170 s b inst)

private theorem ec53842_526_1_10180 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_323 ec53842_526_1_175) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5090 ec53842_526_1_3534) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8725 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_323 ec53842_526_1_175) ec53842_526_1_183 ec53842_526_1_5090 ec53842_526_1_3534 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8718 s b inst) ec53842_526_1_323 ec53842_526_1_175 ec53842_526_1_3748 ec53842_526_1_3734 (ec53842_526_1_8722 s b inst ec53842_526_1_174 ec53842_526_1_3604 (nat_lit 3) (ec53842_526_1_8721 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst))) (ec53842_526_1_8721 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst))) (ec53842_526_1_9619 s b inst)

private theorem ec53842_526_1_10181 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5090 ec53842_526_1_3534) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10180 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec53842_526_1_10189 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5602) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5602 Bool.false (nat_lit 499) (ec53842_526_1_10176 s p)

private theorem ec53842_526_1_10190 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 37401142543751129340168896383)) ec53842_526_1_5591) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5591 Bool.false (nat_lit 37401142543751129340168896383) (ec53842_526_1_10181 s b inst)

private theorem ec53842_526_1_10192 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4924 ec53842_526_1_3817) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_6678 s) ec53842_526_1_512 ec53842_526_1_4924 ec53842_526_1_3817 (ec53842_526_1_9466 s p) (ec53842_526_1_9974 s p)

private theorem ec53842_526_1_10201 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5605 ec53842_526_1_5023) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5605 ec53842_526_1_5023 Bool.false Bool.false (ec53842_526_1_10190 s b inst)

private theorem ec53842_526_1_10213 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5254 ec53842_526_1_6068) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5254 ec53842_526_1_6068 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5216 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_6806 b inst) (ec53842_526_1_6874 b inst) ec53842_526_1_4406 ec53842_526_1_3337 (ec53842_526_1_8721 s b inst ec53842_526_1_2493 (ec53842_526_1_6806 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) (ec53842_526_1_6614 b inst)))) (ec53842_526_1_8724 s b inst ec53842_526_1_5585 ec53842_526_1_5488 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5570 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6480 s) (ec53842_526_1_6469 s) ec53842_526_1_4575 ec53842_526_1_4487 (ec53842_526_1_8721 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)) (ec53842_526_1_6437 s))) (ec53842_526_1_8726 s b inst ec53842_526_1_5460 Bool.false (nat_lit 830472191) (ec53842_526_1_8725 s b inst (ec53842_526_1_6657 s) (ec53842_526_1_6675 s) ec53842_526_1_4107 ec53842_526_1_4613 (ec53842_526_1_8722 s b inst (ec53842_526_1_6522 s) ec53842_526_1_4016 (nat_lit 10000) (ec53842_526_1_8721 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst)) (ec53842_526_1_6965 s))))

private theorem ec53842_526_1_10221 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5208 ec53842_526_1_4901) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_5208 ec53842_526_1_4901 Bool.true Bool.true (ec53842_526_1_8641 s B ec53842_526_1_5165 Bool.true (nat_lit 99) (ec53842_526_1_8639 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6712 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6479 s) ec53842_526_1_512) ec53842_526_1_2634 ec53842_526_1_4596 (ec53842_526_1_8645 s B (ec53842_526_1_6712 s) ec53842_526_1_2462 (nat_lit 65536) (ec53842_526_1_8637 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B))) (ec53842_526_1_8644 s B (ec53842_526_1_6479 s) ec53842_526_1_512 ec53842_526_1_3589 ec53842_526_1_2303 (ec53842_526_1_9066 s B) (ec53842_526_1_9532 s B)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6479 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1))) (ec53842_526_1_8647 s B ec53842_526_1_2574 ec53842_526_1_4138 Bool.true Bool.true (ec53842_526_1_8641 s B ec53842_526_1_2326 Bool.true (nat_lit 79228162514264337524824368742329) (ec53842_526_1_8639 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8633 s B)) (ec53842_526_1_9528 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8639 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2754 ec53842_526_1_2364 (ec53842_526_1_8645 s B ec53842_526_1_1638 ec53842_526_1_2679 (nat_lit 100) (ec53842_526_1_8637 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B))) (ec53842_526_1_8651 s B (nat_lit 70) (ec53842_526_1_9528 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))

private theorem ec53842_526_1_10227 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_5949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5856 ec53842_526_1_5949) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_5856 ec53842_526_1_5949 Bool.true Bool.false (ec53842_526_1_10221 s B)

private theorem ec53842_526_1_10232 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5127 ec53842_526_1_3433) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5127 ec53842_526_1_3433 Bool.false Bool.true (ec53842_526_1_8726 s b inst ec53842_526_1_5101 Bool.false (nat_lit 127) (ec53842_526_1_8730 s b inst (ec53842_526_1_6691 b inst) (ec53842_526_1_6522 s) ec53842_526_1_3418 ec53842_526_1_4057 (ec53842_526_1_8721 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)) (ec53842_526_1_9561 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) (ec53842_526_1_6656 s b inst hb) (ec53842_526_1_7604 b inst inst_1)))) (ec53842_526_1_8726 s b inst ec53842_526_1_3308 Bool.true (nat_lit 285767534043495568916428618797) (ec53842_526_1_8733 s b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8718 s b inst)) (ec53842_526_1_9651 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53842_526_1_10238 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6142 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5594 ec53842_526_1_6142) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5594 ec53842_526_1_6142 Bool.true Bool.true (ec53842_526_1_10232 s b inst inst_1 hb)

private theorem ec53842_526_1_10244 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p)) (Nat.add ec53842_526_1_4497 ec53842_526_1_4550) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p) ec53842_526_1_4497 ec53842_526_1_4550 (ec53842_526_1_8978 s p ec53842_526_1_1923 (ec53842_526_1_7080 s p) (ec53842_526_1_8552 s p) (ec53842_526_1_9713 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2027 (ec53842_526_1_7353 s p) (ec53842_526_1_8609 s p) (ec53842_526_1_9703 s p))

private theorem ec53842_526_1_10245 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6874 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6691 b inst) ec53842_526_1_183) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3336 ec53842_526_1_4897) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8729 s b inst (ec53842_526_1_6874 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6691 b inst) ec53842_526_1_183) ec53842_526_1_3336 ec53842_526_1_4897 (ec53842_526_1_8721 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)) (ec53842_526_1_8734 s b inst (ec53842_526_1_6691 b inst) ec53842_526_1_183 ec53842_526_1_3424 ec53842_526_1_3534 (ec53842_526_1_8716 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)) (ec53842_526_1_9619 s b inst))

private theorem ec53842_526_1_10247 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3336 ec53842_526_1_4897) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_10245 s b inst ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53842_526_1_6646 b inst) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (ec53842_526_1_7075 b inst) (@Eq.refl Bool Bool.true)).1 (ec53842_526_1_7604 b inst inst_1))

private theorem ec53842_526_1_10252 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 127)) ec53842_526_1_5441) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5441 Bool.false (nat_lit 127) (ec53842_526_1_10247 s b inst inst_1)

private theorem ec53842_526_1_10256 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5772 ec53842_526_1_4101) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6795 s) (ec53842_526_1_6753 s) ec53842_526_1_5772 ec53842_526_1_4101 (ec53842_526_1_8983 s p ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_4812 ec53842_526_1_4991 (ec53842_526_1_8977 s p ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p) (ec53842_526_1_9571 s p)) (ec53842_526_1_8977 s p ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p) (ec53842_526_1_8973 s p))) (ec53842_526_1_8978 s p ec53842_526_1_993 (ec53842_526_1_6753 s) (ec53842_526_1_7492 s p) (ec53842_526_1_9738 s p))

private theorem ec53842_526_1_10257 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1796) (Nat.add ec53842_526_1_4823 ec53842_526_1_3968) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_4823 ec53842_526_1_3968 (ec53842_526_1_8978 s p ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p) (ec53842_526_1_9571 s p)) (ec53842_526_1_9899 s p)

private theorem ec53842_526_1_10258 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5772 ec53842_526_1_4101) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10256 s p (ec53842_526_1_7881 s genericMarker)

private theorem ec53842_526_1_10261 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5347 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5478 ec53842_526_1_5347) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5478 ec53842_526_1_5347 Bool.false Bool.true (ec53842_526_1_10252 s b inst inst_1)

private theorem ec53842_526_1_10268 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6593 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6544 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4626 ec53842_526_1_4392) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6544 s)) (ec53842_526_1_6593 s) ec53842_526_1_4626 ec53842_526_1_4392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_8979 s p) (ec53842_526_1_6544 s) ec53842_526_1_4626 (ec53842_526_1_9704 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1654 (ec53842_526_1_6593 s) (ec53842_526_1_8128 s p) (ec53842_526_1_9720 s p))

private theorem ec53842_526_1_10269 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4626 ec53842_526_1_4392) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10268 s p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53842_526_1_6544 s))

private theorem ec53842_526_1_10272 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5985) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5985 Bool.false (nat_lit 4915199) (ec53842_526_1_10258 s genericMarker p)

private theorem ec53842_526_1_10273 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add ec53842_526_1_5998 ec53842_526_1_6182) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8022 s ec53842_526_1_5998 ec53842_526_1_6182 Bool.true Bool.true (ec53842_526_1_8022 s ec53842_526_1_3862 ec53842_526_1_5819 Bool.true Bool.true (ec53842_526_1_8022 s ec53842_526_1_2154 ec53842_526_1_2262 Bool.true Bool.false (ec53842_526_1_8021 s ec53842_526_1_1931 Bool.true (nat_lit 287119882158474428743679999929) (ec53842_526_1_8023 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1782 (ec53842_526_1_8024 s) (ec53842_526_1_9237 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8021 s ec53842_526_1_2040 Bool.false (nat_lit 49) (ec53842_526_1_8026 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_1979 (ec53842_526_1_8024 s) (ec53842_526_1_8008 s ec53842_526_1_125 ec53842_526_1_513 ec53842_526_1_879 (ec53842_526_1_9191 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec53842_526_1_8022 s ec53842_526_1_3611 ec53842_526_1_5551 Bool.true Bool.false (ec53842_526_1_8023 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2233 ec53842_526_1_1947 (ec53842_526_1_8019 s ec53842_526_1_1638 ec53842_526_1_2058 (nat_lit 100) (ec53842_526_1_8007 s ec53842_526_1_287 ec53842_526_1_1638 ec53842_526_1_1840 (ec53842_526_1_9180 s))) (ec53842_526_1_8046 s (nat_lit 70) (ec53842_526_1_9237 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec53842_526_1_8022 s ec53842_526_1_4470 ec53842_526_1_4536 Bool.false Bool.false (ec53842_526_1_8021 s ec53842_526_1_4401 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8011 s) (ec53842_526_1_6694 s) (ec53842_526_1_6722 s) ec53842_526_1_2680 ec53842_526_1_2947 (ec53842_526_1_8007 s ec53842_526_1_1142 (ec53842_526_1_6694 s) (ec53842_526_1_7505 s) (ec53842_526_1_9057 s)) (ec53842_526_1_8018 s (ec53842_526_1_6523 s) ec53842_526_1_2822 (nat_lit 250) (ec53842_526_1_8965 s)) (ec53842_526_1_6963 s))) (ec53842_526_1_8021 s ec53842_526_1_4435 Bool.false (nat_lit 49) (ec53842_526_1_8026 s (ec53842_526_1_6738 s) (ec53842_526_1_6687 s) ec53842_526_1_2962 ec53842_526_1_2773 (ec53842_526_1_8019 s (ec53842_526_1_6523 s) ec53842_526_1_2827 (nat_lit 5000) (ec53842_526_1_8007 s ec53842_526_1_1400 (ec53842_526_1_6523 s) (ec53842_526_1_7781 s) (ec53842_526_1_8737 s))) (ec53842_526_1_8008 s ec53842_526_1_1256 (ec53842_526_1_6687 s) (ec53842_526_1_7666 s) (ec53842_526_1_8966 s)) (ec53842_526_1_6961 s)))))) (ec53842_526_1_8022 s ec53842_526_1_5656 ec53842_526_1_5959 Bool.true Bool.true (ec53842_526_1_8022 s ec53842_526_1_4120 ec53842_526_1_5059 Bool.false Bool.true (ec53842_526_1_8021 s ec53842_526_1_4014 Bool.false (nat_lit 49) (ec53842_526_1_8026 s (ec53842_526_1_6753 s) (ec53842_526_1_6868 s) ec53842_526_1_2537 ec53842_526_1_2311 (ec53842_526_1_8007 s ec53842_526_1_923 (ec53842_526_1_6753 s) (ec53842_526_1_7106 s) (ec53842_526_1_9115 s)) (ec53842_526_1_8008 s ec53842_526_1_729 (ec53842_526_1_6868 s) ec53842_526_1_4591 (ec53842_526_1_9135 s)) (ec53842_526_1_8680 s))) (ec53842_526_1_8021 s ec53842_526_1_5003 Bool.true (nat_lit 237499) (ec53842_526_1_8023 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3138 ec53842_526_1_4054 (ec53842_526_1_8019 s (ec53842_526_1_6726 s) ec53842_526_1_2959 (nat_lit 65536) (ec53842_526_1_8007 s ec53842_526_1_1561 (ec53842_526_1_6726 s) (ec53842_526_1_7893 s) (ec53842_526_1_8014 s))) (ec53842_526_1_8016 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2822 ec53842_526_1_1878 (ec53842_526_1_8965 s) (ec53842_526_1_8046 s (nat_lit 1048576) (ec53842_526_1_9237 s))) (ec53842_526_1_7805 s genericMarker)))) (ec53842_526_1_8022 s ec53842_526_1_4904 ec53842_526_1_5516 Bool.false Bool.true (ec53842_526_1_8021 s ec53842_526_1_4860 Bool.false (nat_lit 49) (ec53842_526_1_8026 s (ec53842_526_1_6795 s) (ec53842_526_1_6753 s) ec53842_526_1_4077 ec53842_526_1_2483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8011 s) ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_2217 ec53842_526_1_2710 (ec53842_526_1_8007 s ec53842_526_1_419 ec53842_526_1_1804 ec53842_526_1_3533 (ec53842_526_1_9159 s)) (ec53842_526_1_8007 s ec53842_526_1_1256 (ec53842_526_1_6687 s) (ec53842_526_1_7666 s) (ec53842_526_1_8966 s))) (ec53842_526_1_8008 s ec53842_526_1_923 (ec53842_526_1_6753 s) (ec53842_526_1_7106 s) (ec53842_526_1_9115 s)) (ec53842_526_1_7881 s genericMarker))) (ec53842_526_1_8022 s ec53842_526_1_4679 ec53842_526_1_4188 Bool.true Bool.true (ec53842_526_1_8021 s ec53842_526_1_4612 Bool.true (nat_lit 49) (ec53842_526_1_8023 s ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_1930 ec53842_526_1_3866 (ec53842_526_1_8007 s ec53842_526_1_125 ec53842_526_1_513 ec53842_526_1_879 (ec53842_526_1_9191 s)) (ec53842_526_1_8016 s ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_2218 ec53842_526_1_2236 (ec53842_526_1_8008 s ec53842_526_1_419 ec53842_526_1_1804 ec53842_526_1_3533 (ec53842_526_1_9159 s)) (ec53842_526_1_9213 s)) ec53842_526_1_6360)) (ec53842_526_1_8021 s ec53842_526_1_4103 Bool.true (nat_lit 15564799999) (ec53842_526_1_8023 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1886 ec53842_526_1_2981 (ec53842_526_1_8019 s ec53842_526_1_335 ec53842_526_1_1785 (nat_lit 18446744073709551616) (ec53842_526_1_8007 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1148479528633897716033127401600)) (ec53842_526_1_9211 s))) (ec53842_526_1_8008 s ec53842_526_1_1561 (ec53842_526_1_6726 s) (ec53842_526_1_7893 s) (ec53842_526_1_8014 s)) (ec53842_526_1_9261 s genericMarker))))))

private theorem ec53842_526_1_10283 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_4472 ec53842_526_1_5937) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_4472 ec53842_526_1_5937 Bool.false Bool.true (ec53842_526_1_8641 s B ec53842_526_1_4391 Bool.false (nat_lit 99) (ec53842_526_1_8642 s B (ec53842_526_1_6496 s) (ec53842_526_1_6775 s) ec53842_526_1_2830 ec53842_526_1_2703 (ec53842_526_1_8637 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)) (ec53842_526_1_8638 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)) (ec53842_526_1_6619 s))) (ec53842_526_1_9957 s genericMarker B hB)

private theorem ec53842_526_1_10284 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4993 ec53842_526_1_5565) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) ec53842_526_1_4993 ec53842_526_1_5565 (ec53842_526_1_8985 s p (ec53842_526_1_6868 s) ec53842_526_1_4977 (nat_lit 65536) (ec53842_526_1_8977 s p ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p) (ec53842_526_1_9232 s p))) (ec53842_526_1_10192 s p)

private theorem ec53842_526_1_10286 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5548) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5548 Bool.false (nat_lit 499) (ec53842_526_1_10269 s p)

private theorem ec53842_526_1_10287 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4993 ec53842_526_1_5565) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10284 s p (ec53842_526_1_7554 s)

private theorem ec53842_526_1_10292 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5995 ec53842_526_1_6221) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5995 ec53842_526_1_6221 Bool.false Bool.true (ec53842_526_1_10272 s genericMarker p)

private theorem ec53842_526_1_10296 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_6120 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_6085 ec53842_526_1_6120) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_6085 ec53842_526_1_6120 Bool.true Bool.true (ec53842_526_1_10283 s genericMarker B hB)

private theorem ec53842_526_1_10301 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4847 ec53842_526_1_5433) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9828 s b inst (ec53842_526_1_8726 s b inst ec53842_526_1_5399 Bool.false (nat_lit 127) (ec53842_526_1_8725 s b inst (ec53842_526_1_6949 s) (ec53842_526_1_6931 s) ec53842_526_1_4346 ec53842_526_1_4193 (ec53842_526_1_8722 s b inst (ec53842_526_1_6794 s) ec53842_526_1_4280 (nat_lit 100) (ec53842_526_1_8721 s b inst ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst) (ec53842_526_1_9482 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)) (ec53842_526_1_7137 s)))

private theorem ec53842_526_1_10303 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5573 ec53842_526_1_5642) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5573 ec53842_526_1_5642 Bool.false Bool.false (ec53842_526_1_10286 s p)

private theorem ec53842_526_1_10304 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 74)) ec53842_526_1_5987) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5987 Bool.true (nat_lit 74) (ec53842_526_1_10287 s p)

private theorem ec53842_526_1_10310 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4785 ec53842_526_1_4051) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) ec53842_526_1_4785 ec53842_526_1_4051 (ec53842_526_1_8985 s p (ec53842_526_1_6483 s) ec53842_526_1_4760 (nat_lit 10) (ec53842_526_1_8977 s p ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p) (ec53842_526_1_9614 s p))) (ec53842_526_1_9856 s p)

private theorem ec53842_526_1_10315 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4785 ec53842_526_1_4051) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10310 s p (ec53842_526_1_8171 s (ec53842_526_1_7479 s genericMarker) ec53842_526_1_6331)

private theorem ec53842_526_1_10316 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5996 ec53842_526_1_5934) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5996 ec53842_526_1_5934 Bool.true Bool.false (ec53842_526_1_10304 s p)

private theorem ec53842_526_1_10323 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 49)) ec53842_526_1_5537) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5537 Bool.true (nat_lit 49) (ec53842_526_1_10315 s genericMarker p)

private theorem ec53842_526_1_10327 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6826 s) (ec53842_526_1_7627 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4344 ec53842_526_1_4427) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6826 s) (ec53842_526_1_7627 s p) ec53842_526_1_4344 ec53842_526_1_4427 (ec53842_526_1_8977 s p ec53842_526_1_1592 (ec53842_526_1_6826 s) (ec53842_526_1_7980 s p) (ec53842_526_1_9723 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1740 (ec53842_526_1_7627 s p) (ec53842_526_1_8196 s p) (ec53842_526_1_9716 s p))

private theorem ec53842_526_1_10332 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5728 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5564 ec53842_526_1_5728) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5564 ec53842_526_1_5728 Bool.true Bool.true (ec53842_526_1_10323 s genericMarker p)

private theorem ec53842_526_1_10340 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6826 s) (ec53842_526_1_6593 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4368 ec53842_526_1_4335) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6593 s) (ec53842_526_1_6826 s) ec53842_526_1_4368 ec53842_526_1_4335 (ec53842_526_1_8977 s p ec53842_526_1_1654 (ec53842_526_1_6593 s) (ec53842_526_1_8128 s p) (ec53842_526_1_9720 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1592 (ec53842_526_1_6826 s) (ec53842_526_1_7980 s p) (ec53842_526_1_9723 s p))

private theorem ec53842_526_1_10341 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4368 ec53842_526_1_4335) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10340 s p (ec53842_526_1_6692 s).2

private theorem ec53842_526_1_10352 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5471) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5471 Bool.false (nat_lit 499) (ec53842_526_1_10341 s p)

private theorem ec53842_526_1_10353 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (Nat.add (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (Nat.mul (Nat.succ n) (Nat.add (ec53842_526_1_3687 ec53842_526_1_373) ec53842_526_1_4626)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (ec53842_526_1_6544 s) (ec53842_526_1_140 s) ec53842_526_1_4626 (ec53842_526_1_3687 ec53842_526_1_373) (ec53842_526_1_9704 s p) (ec53842_526_1_9820 s p)

private theorem ec53842_526_1_10354 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (Nat.add (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (Nat.mul (Nat.succ (nat_lit 349)) (Nat.add (ec53842_526_1_3687 ec53842_526_1_373) ec53842_526_1_4626)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10353 s p (nat_lit 349)

private theorem ec53842_526_1_10355 :
    ∀ (s : Nat) (p : Nat.Primes) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10354 s p (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10356 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) Bool.true → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10355 s p Bool.true

private theorem ec53842_526_1_10366 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6819 s) (ec53842_526_1_6868 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (Nat.add ec53842_526_1_5998 ec53842_526_1_6182) (ec53842_526_1_6819 s) (ec53842_526_1_6868 s) (Nat.add ec53842_526_1_2628 ec53842_526_1_2236) (ec53842_526_1_1707 ec53842_526_1_729) (ec53842_526_1_8016 s (ec53842_526_1_6694 s) ec53842_526_1_1796 ec53842_526_1_2628 ec53842_526_1_2236 (ec53842_526_1_8008 s ec53842_526_1_1142 (ec53842_526_1_6694 s) (ec53842_526_1_7505 s) (ec53842_526_1_9057 s)) (ec53842_526_1_9213 s)) (ec53842_526_1_8007 s ec53842_526_1_729 (ec53842_526_1_6868 s) ec53842_526_1_4591 (ec53842_526_1_9135 s)) (nat_lit 49) (@Eq.refl Bool Bool.true) (ec53842_526_1_10273 s genericMarker)

private theorem ec53842_526_1_10371 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5490 ec53842_526_1_6093) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5490 ec53842_526_1_6093 Bool.false Bool.false (ec53842_526_1_10352 s p)

private theorem ec53842_526_1_10376 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5629 ec53842_526_1_5792) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10144 s p (ec53842_526_1_8993 s p ec53842_526_1_5779 Bool.false (nat_lit 499) (ec53842_526_1_8981 s p (ec53842_526_1_6678 s) (ec53842_526_1_6659 s) ec53842_526_1_4923 ec53842_526_1_4900 (ec53842_526_1_8977 s p ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p) (ec53842_526_1_9382 s p)) (ec53842_526_1_8978 s p ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p) (ec53842_526_1_9467 s p)) (ec53842_526_1_6625 s)))

private theorem ec53842_526_1_10378 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6678 s) (ec53842_526_1_6676 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6678 s) (ec53842_526_1_6676 s)) (ec53842_526_1_6868 s) (ec53842_526_1_6819 s) (ec53842_526_1_316 (ec53842_526_1_6678 s) (ec53842_526_1_6544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6597 s) (ec53842_526_1_6678 s) (ec53842_526_1_7711 s genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)))) (ec53842_526_1_10366 s genericMarker)

private theorem ec53842_526_1_10381 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6676 s) (ec53842_526_1_6678 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6678 s) (ec53842_526_1_6676 s) (ec53842_526_1_10378 s genericMarker)

private theorem ec53842_526_1_10385 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7080 s p) (ec53842_526_1_7084 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4508 ec53842_526_1_4050) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7080 s p) (ec53842_526_1_7084 s p) ec53842_526_1_4508 ec53842_526_1_4050 (ec53842_526_1_8977 s p ec53842_526_1_1923 (ec53842_526_1_7080 s p) (ec53842_526_1_8552 s p) (ec53842_526_1_9713 s p)) (ec53842_526_1_9783 s p)

private theorem ec53842_526_1_10393 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6146 ec53842_526_1_6087) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6146 ec53842_526_1_6087 Bool.false Bool.false (ec53842_526_1_10376 s p)

private theorem ec53842_526_1_10398 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4508 ec53842_526_1_4050) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10385 s p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6996 s p) (ec53842_526_1_6976 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_2410 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_6996 s p) (ec53842_526_1_6976 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6448 s (ec53842_526_1_6764 s p)) (ec53842_526_1_6996 s p) (ec53842_526_1_7096 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_2410 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6475 s) (ec53842_526_1_6936 s p) (ec53842_526_1_7096 s p) (ec53842_526_1_6443 s) (ec53842_526_1_6846 s p) (ec53842_526_1_6818 s p (ec53842_526_1_6475 s) ec53842_526_1_335 (ec53842_526_1_6475 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6475 s)))) (ec53842_526_1_6839 s p (ec53842_526_1_2410 s) (ec53842_526_1_6936 s p) (ec53842_526_1_6475 s) (ec53842_526_1_7096 s p) (ec53842_526_1_6846 s p) (ec53842_526_1_6443 s) (ec53842_526_1_6954 s p (ec53842_526_1_6475 s) (ec53842_526_1_6475 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6475 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6976 s p)) (ec53842_526_1_6645 s p)))

private theorem ec53842_526_1_10404 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5132 ec53842_526_1_5157) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5132 ec53842_526_1_5157 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5092 Bool.false (nat_lit 292196426123055697970069502) (ec53842_526_1_8730 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53842_526_1_169) ec53842_526_1_3567 ec53842_526_1_3940 (ec53842_526_1_8722 s b inst ec53842_526_1_1696 ec53842_526_1_3472 (nat_lit 594) (ec53842_526_1_9628 s b inst)) (ec53842_526_1_8723 s b inst ec53842_526_1_169 ec53842_526_1_3856 (nat_lit 256) (ec53842_526_1_8716 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (ec53842_526_1_8726 s b inst ec53842_526_1_5111 Bool.false (nat_lit 35668509048224572506111) (ec53842_526_1_8730 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_183) ec53842_526_1_1329 ec53842_526_1_3668 ec53842_526_1_3923 (ec53842_526_1_8722 s b inst ec53842_526_1_183 ec53842_526_1_3557 (nat_lit 1048576) (ec53842_526_1_8721 s b inst ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst) (ec53842_526_1_9610 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)) (ec53842_526_1_1435 ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_1329 ec53842_526_1_539 ec53842_526_1_342 ec53842_526_1_1362)).1))

private theorem ec53842_526_1_10410 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5404) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5404 Bool.false (nat_lit 499) (ec53842_526_1_10398 s p)

private theorem ec53842_526_1_10490 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3867 ec53842_526_1_4274) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10006 s p (ec53842_526_1_8978 s p ec53842_526_1_1407 (ec53842_526_1_6726 s) (ec53842_526_1_7909 s p) (ec53842_526_1_9727 s p))

private theorem ec53842_526_1_10495 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4046 ec53842_526_1_5678) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9822 s p (ec53842_526_1_9832 s p)

private theorem ec53842_526_1_10496 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5681 ec53842_526_1_5722) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9977 s p (ec53842_526_1_8993 s p ec53842_526_1_5711 Bool.false (nat_lit 499) (ec53842_526_1_8981 s p (ec53842_526_1_7346 s p) (ec53842_526_1_7266 s p) ec53842_526_1_4843 ec53842_526_1_4735 (ec53842_526_1_8977 s p ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p) (ec53842_526_1_9545 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p) (ec53842_526_1_9636 s p)) (ec53842_526_1_7851 s p)))

private theorem ec53842_526_1_10497 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4046 ec53842_526_1_5678) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10495 s p ((ec53842_526_1_7056 s p).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_7056 s p).1 ((ec53842_526_1_6545 s).1 ec53842_526_1_6338) (ec53842_526_1_7509 s p)))

private theorem ec53842_526_1_10499 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4201 ec53842_526_1_3817) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4201 ec53842_526_1_3817 (ec53842_526_1_8978 s p ec53842_526_1_1307 (ec53842_526_1_6523 s) (ec53842_526_1_7795 s p) (ec53842_526_1_9730 s p)) (ec53842_526_1_9974 s p)

private theorem ec53842_526_1_10515 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5924) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5924 Bool.false (nat_lit 499) (ec53842_526_1_10497 s p)

private theorem ec53842_526_1_10519 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5732 ec53842_526_1_6062) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9861 s B (ec53842_526_1_9837 s B)

private theorem ec53842_526_1_10530 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) ec53842_526_1_6277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_6223 ec53842_526_1_6277) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_6223 ec53842_526_1_6277 Bool.true Bool.true (ec53842_526_1_10519 s B)

private theorem ec53842_526_1_10538 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3867 ec53842_526_1_4274) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10490 s p (ec53842_526_1_9261 s genericMarker)

private theorem ec53842_526_1_10544 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 1610612735999999)) ec53842_526_1_5305) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5305 Bool.true (nat_lit 1610612735999999) (ec53842_526_1_10538 s genericMarker p)

private theorem ec53842_526_1_10553 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5327 ec53842_526_1_5618) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5327 ec53842_526_1_5618 Bool.true Bool.false (ec53842_526_1_10544 s genericMarker p)

private theorem ec53842_526_1_10568 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3984 ec53842_526_1_3839) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9929 s p (ec53842_526_1_9973 s p)

private theorem ec53842_526_1_10569 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3984 ec53842_526_1_3839) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10568 s p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10582 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5314 ec53842_526_1_5918) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5314 ec53842_526_1_5918 Bool.true Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5278 Bool.true (nat_lit 35668509048224572506111) (ec53842_526_1_8733 s b inst ec53842_526_1_1329 (ec53842_526_1_6866 s) ec53842_526_1_3928 ec53842_526_1_4162 (ec53842_526_1_8721 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst)) (ec53842_526_1_1396 (nat_lit 0) (ec53842_526_1_6866 s) (ec53842_526_1_1393 (nat_lit 0) (ec53842_526_1_6647 s) (ec53842_526_1_7525 s genericMarker))))) (ec53842_526_1_10301 s b inst)

private theorem ec53842_526_1_10583 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7627 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4451 ec53842_526_1_5569) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7627 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p)) ec53842_526_1_4451 ec53842_526_1_5569 (ec53842_526_1_8977 s p ec53842_526_1_1740 (ec53842_526_1_7627 s p) (ec53842_526_1_8196 s p) (ec53842_526_1_9716 s p)) (ec53842_526_1_10244 s p)

private theorem ec53842_526_1_10584 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 49151)) ec53842_526_1_5187) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5187 Bool.true (nat_lit 49151) (ec53842_526_1_10569 s p)

private theorem ec53842_526_1_10590 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5605 ec53842_526_1_5023) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10201 s b inst (ec53842_526_1_8726 s b inst ec53842_526_1_4969 Bool.false (nat_lit 112203427631253388020506689151) (ec53842_526_1_8725 s b inst ec53842_526_1_1696 ec53842_526_1_174 ec53842_526_1_3472 ec53842_526_1_3598 (ec53842_526_1_9628 s b inst) (ec53842_526_1_8716 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

private theorem ec53842_526_1_10598 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5244 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5232 ec53842_526_1_5244) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5232 ec53842_526_1_5244 Bool.true Bool.true (ec53842_526_1_10584 s p)

private theorem ec53842_526_1_10601 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6007 ec53842_526_1_6115) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6007 ec53842_526_1_6115 Bool.false Bool.false (ec53842_526_1_10590 s b inst)

private theorem ec53842_526_1_10619 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3941 ec53842_526_1_4008) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10105 s p (ec53842_526_1_10005 s p)

private theorem ec53842_526_1_10636 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5684 ec53842_526_1_5704) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10131 s genericMarker b inst (ec53842_526_1_10039 s genericMarker b inst)

private theorem ec53842_526_1_10643 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5856 ec53842_526_1_5949) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10227 s B (ec53842_526_1_9886 s B)

private theorem ec53842_526_1_10652 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_6281 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_6205 ec53842_526_1_6281) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_6205 ec53842_526_1_6281 Bool.true Bool.true (ec53842_526_1_10643 s B)

private theorem ec53842_526_1_10665 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3821 ec53842_526_1_5534) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9927 s p (ec53842_526_1_10257 s p)

private theorem ec53842_526_1_10666 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3821 ec53842_526_1_5534) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10665 s p ec53842_526_1_6360

private theorem ec53842_526_1_10667 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5825) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5825 Bool.true (nat_lit 4915199) (ec53842_526_1_10666 s p)

private theorem ec53842_526_1_10669 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4667 ec53842_526_1_4924) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6676 s) (ec53842_526_1_6678 s) ec53842_526_1_4667 ec53842_526_1_4924 (ec53842_526_1_8985 s p (ec53842_526_1_6544 s) ec53842_526_1_4617 (nat_lit 2) (ec53842_526_1_8977 s p ec53842_526_1_2216 (ec53842_526_1_6544 s) (ec53842_526_1_8661 s p) (ec53842_526_1_9693 s p))) (ec53842_526_1_9466 s p) (ec53842_526_1_10381 s genericMarker)

private theorem ec53842_526_1_10673 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5176 ec53842_526_1_5896) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5176 ec53842_526_1_5896 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5134 Bool.false (nat_lit 37401142543751129340168896383) (ec53842_526_1_8725 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_526_1_169) ec53842_526_1_175 ec53842_526_1_3883 ec53842_526_1_3715 (ec53842_526_1_8722 s b inst ec53842_526_1_169 ec53842_526_1_3816 (nat_lit 2) (ec53842_526_1_8721 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec53842_526_1_10404 s b inst)

private theorem ec53842_526_1_10675 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 424)) ec53842_526_1_5719) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5719 Bool.true (nat_lit 424) (ec53842_526_1_10669 s genericMarker p)

private theorem ec53842_526_1_10682 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6195 ec53842_526_1_6189) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10179 s b inst (ec53842_526_1_10213 s b inst)

private theorem ec53842_526_1_10703 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5573 ec53842_526_1_5642) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10303 s p (ec53842_526_1_10153 s p)

private theorem ec53842_526_1_10713 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5686 ec53842_526_1_5427) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9921 s p (ec53842_526_1_10410 s p)

private theorem ec53842_526_1_10729 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4347 ec53842_526_1_5284) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4347 ec53842_526_1_5284 (ec53842_526_1_8985 s p (ec53842_526_1_6726 s) ec53842_526_1_4293 (nat_lit 65536) (ec53842_526_1_8977 s p ec53842_526_1_1407 (ec53842_526_1_6726 s) (ec53842_526_1_7909 s p) (ec53842_526_1_9727 s p))) (ec53842_526_1_10499 s p)

private theorem ec53842_526_1_10730 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4347 ec53842_526_1_5284) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10729 s p (ec53842_526_1_7805 s genericMarker)

private theorem ec53842_526_1_10733 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 24575999999)) ec53842_526_1_5773) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5773 Bool.true (nat_lit 24575999999) (ec53842_526_1_10730 s genericMarker p)

private theorem ec53842_526_1_10735 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6234 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5783 ec53842_526_1_6234) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5783 ec53842_526_1_6234 Bool.true Bool.true (ec53842_526_1_10733 s genericMarker p)

private theorem ec53842_526_1_10744 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5827 ec53842_526_1_6137) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5827 ec53842_526_1_6137 Bool.true Bool.true (ec53842_526_1_8726 s b inst ec53842_526_1_5820 Bool.true (nat_lit 12671) (ec53842_526_1_8733 s b inst (ec53842_526_1_6830 s) (ec53842_526_1_6705 s) ec53842_526_1_4663 ec53842_526_1_5282 (ec53842_526_1_8722 s b inst (ec53842_526_1_6675 s) ec53842_526_1_4608 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6480 s) ec53842_526_1_512 ec53842_526_1_4570 ec53842_526_1_3334 (ec53842_526_1_8716 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)) (ec53842_526_1_9660 s b inst)) (ec53842_526_1_7179 s))) (ec53842_526_1_10636 s genericMarker b inst)

private theorem ec53842_526_1_10746 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5685 ec53842_526_1_6139) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9970 s p (ec53842_526_1_10496 s p)

private theorem ec53842_526_1_10748 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6228 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6257 ec53842_526_1_6228) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6257 ec53842_526_1_6228 Bool.true Bool.true (ec53842_526_1_10744 s genericMarker b inst)

private theorem ec53842_526_1_10754 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6249 ec53842_526_1_6287) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6249 ec53842_526_1_6287 Bool.false Bool.false (ec53842_526_1_10746 s p)

private theorem ec53842_526_1_10785 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5327 ec53842_526_1_5618) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10553 s genericMarker p (ec53842_526_1_10189 s p)

private theorem ec53842_526_1_10790 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6054 ec53842_526_1_6114) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6054 ec53842_526_1_6114 Bool.true Bool.true (ec53842_526_1_10785 s genericMarker p)

private theorem ec53842_526_1_10805 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5996 ec53842_526_1_5934) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10316 s p (ec53842_526_1_10515 s p)

private theorem ec53842_526_1_10806 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5594 ec53842_526_1_6142) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10238 s b inst inst_1 hb (ec53842_526_1_10582 s genericMarker b inst)

private theorem ec53842_526_1_10808 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6245 ec53842_526_1_6315) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6245 ec53842_526_1_6315 Bool.true Bool.false (ec53842_526_1_10806 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_10839 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5564 ec53842_526_1_5728) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10332 s genericMarker p (ec53842_526_1_10675 s genericMarker p)

private theorem ec53842_526_1_10850 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5490 ec53842_526_1_6093) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10371 s p (ec53842_526_1_10703 s p)

private theorem ec53842_526_1_10853 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5232 ec53842_526_1_5244) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10598 s p (ec53842_526_1_10619 s p)

private theorem ec53842_526_1_10854 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6146 ec53842_526_1_6087) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10393 s p (ec53842_526_1_10713 s p)

private theorem ec53842_526_1_10858 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5935 ec53842_526_1_6212) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5935 ec53842_526_1_6212 Bool.true Bool.false (ec53842_526_1_10853 s p)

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
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (Nat.add ec53842_526_1_5190 ec53842_526_1_5817) (ec53842_526_1_7758 s ec53842_526_1_5190 ec53842_526_1_5817 Bool.true Bool.true (ec53842_526_1_7758 s ec53842_526_1_4002 ec53842_526_1_3785 Bool.false Bool.true (ec53842_526_1_7767 s ec53842_526_1_3915 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7743 s) (ec53842_526_1_6633 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6712 s) ec53842_526_1_1796) ec53842_526_1_1668 ec53842_526_1_2881 (ec53842_526_1_7740 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)) (ec53842_526_1_7763 s (ec53842_526_1_6712 s) ec53842_526_1_1796 ec53842_526_1_1541 ec53842_526_1_1551 (ec53842_526_1_7735 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)) (ec53842_526_1_7774 s ec53842_526_1_1638 ec53842_526_1_1381 (nat_lit 1) (ec53842_526_1_7735 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s)))) (ec53842_526_1_316 (ec53842_526_1_6496 s) (ec53842_526_1_6479 s) ((ec53842_526_1_6897 s).1 (ec53842_526_1_7362 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (Nat.add ec53842_526_1_6205 ec53842_526_1_6281) (ec53842_526_1_6496 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6479 s)) (ec53842_526_1_2156 ec53842_526_1_984) (Nat.mul (nat_lit 2) ec53842_526_1_3541) (ec53842_526_1_10952 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)) (ec53842_526_1_10950 s B (ec53842_526_1_6479 s) ec53842_526_1_3541 (nat_lit 2) (ec53842_526_1_10954 s B ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B) (ec53842_526_1_8636 s B))) (nat_lit 99) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10652 s B (ec53842_526_1_10296 s genericMarker B hB (ec53842_526_1_10949 s B ec53842_526_1_5449 ec53842_526_1_5796 Bool.false Bool.true (ec53842_526_1_10946 s B ec53842_526_1_5418 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_10945 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6791 s) (ec53842_526_1_10947 s B)) ec53842_526_1_3313 ec53842_526_1_4865 (ec53842_526_1_10954 s B ec53842_526_1_1593 (ec53842_526_1_10945 s B) (ec53842_526_1_10957 s B) (ec53842_526_1_10955 s B)) (ec53842_526_1_10956 s B (ec53842_526_1_6791 s) (ec53842_526_1_10947 s B) ec53842_526_1_3419 ec53842_526_1_3458 (ec53842_526_1_10952 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)) (ec53842_526_1_10952 s B ec53842_526_1_1807 (ec53842_526_1_10947 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B))) ((ec53842_526_1_10951 s B).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_10951 s B).1 (ec53842_526_1_6566 s).1 (ec53842_526_1_7892 s B hB))))) (ec53842_526_1_10949 s B ec53842_526_1_4411 ec53842_526_1_5315 Bool.true Bool.false (ec53842_526_1_10946 s B ec53842_526_1_4311 Bool.true (nat_lit 4294967295999) (ec53842_526_1_8639 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2312 ec53842_526_1_3089 (ec53842_526_1_10950 s B ec53842_526_1_335 ec53842_526_1_2196 (nat_lit 18446744073709551616) (ec53842_526_1_10954 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350391355958890400)) (ec53842_526_1_9520 s B))) (ec53842_526_1_10952 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B)) (ec53842_526_1_10948 s genericMarker))) (ec53842_526_1_10946 s B ec53842_526_1_5272 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8633 s B) (ec53842_526_1_10953 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_10945 s B) ec53842_526_1_1796) ec53842_526_1_3234 ec53842_526_1_4622 (ec53842_526_1_10954 s B ec53842_526_1_1501 (ec53842_526_1_10953 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)) (ec53842_526_1_10956 s B (ec53842_526_1_10945 s B) ec53842_526_1_1796 ec53842_526_1_3283 ec53842_526_1_2787 (ec53842_526_1_10952 s B ec53842_526_1_1593 (ec53842_526_1_10945 s B) (ec53842_526_1_10957 s B) (ec53842_526_1_10955 s B)) (ec53842_526_1_8643 s B ec53842_526_1_1638 ec53842_526_1_2588 (nat_lit 1) (ec53842_526_1_10952 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B)))) (ec53842_526_1_316 (ec53842_526_1_6750 s B) (ec53842_526_1_7401 s B) (ec53842_526_1_7370 s B hB) h))))))))))) (ec53842_526_1_7758 s ec53842_526_1_1613 ec53842_526_1_2788 Bool.true Bool.true (ec53842_526_1_7767 s ec53842_526_1_1472 Bool.true (nat_lit 9671406556917033389260799929) (ec53842_526_1_7764 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7743 s)) (ec53842_526_1_9049 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_7764 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1579 ec53842_526_1_1378 (ec53842_526_1_7756 s ec53842_526_1_1638 ec53842_526_1_1385 (nat_lit 100) (ec53842_526_1_7740 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s))) (ec53842_526_1_7800 s (nat_lit 70) (ec53842_526_1_9049 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec53842_526_1_7758 s ec53842_526_1_4833 ec53842_526_1_5145 Bool.false Bool.true (ec53842_526_1_7758 s ec53842_526_1_3362 ec53842_526_1_3435 Bool.false Bool.false (ec53842_526_1_7767 s ec53842_526_1_3185 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7743 s) (ec53842_526_1_6712 s) (ec53842_526_1_6673 s) ec53842_526_1_1558 ec53842_526_1_1890 (ec53842_526_1_7740 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)) (ec53842_526_1_7774 s (ec53842_526_1_6523 s) ec53842_526_1_1738 (nat_lit 10) (ec53842_526_1_8732 s)) (ec53842_526_1_6966 s))) (ec53842_526_1_7767 s ec53842_526_1_3279 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7743 s) (ec53842_526_1_6637 s) (ec53842_526_1_6633 s) ec53842_526_1_1882 ec53842_526_1_1632 (ec53842_526_1_7756 s (ec53842_526_1_6523 s) ec53842_526_1_1753 (nat_lit 90) (ec53842_526_1_7740 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s))) (ec53842_526_1_7735 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)) (ec53842_526_1_6964 s)))) (ec53842_526_1_7758 s ec53842_526_1_4246 ec53842_526_1_3274 Bool.true Bool.true (ec53842_526_1_7767 s ec53842_526_1_4148 Bool.true (nat_lit 7999) (ec53842_526_1_7764 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2123 ec53842_526_1_3030 (ec53842_526_1_7756 s (ec53842_526_1_6726 s) ec53842_526_1_1934 (nat_lit 65536) (ec53842_526_1_7740 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s))) (ec53842_526_1_7763 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1738 ec53842_526_1_1403 (ec53842_526_1_8732 s) (ec53842_526_1_7800 s (nat_lit 1048576) (ec53842_526_1_9049 s))) (ec53842_526_1_7727 s genericMarker))) (ec53842_526_1_7767 s ec53842_526_1_3097 Bool.true (nat_lit 524287999) (ec53842_526_1_7764 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1408 ec53842_526_1_1957 (ec53842_526_1_7756 s ec53842_526_1_335 ec53842_526_1_1343 (nat_lit 18446744073709551616) (ec53842_526_1_7740 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200)) (ec53842_526_1_9025 s))) (ec53842_526_1_7735 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s)) (ec53842_526_1_10948 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10960 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → (@LT.lt Real Real.instLT (ec53842_526_1_7493 s B) (ec53842_526_1_6750 s B) → False) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B) (ec53842_526_1_10958 s genericMarker B hB)

private theorem ec53842_526_1_10969 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6245 ec53842_526_1_6315) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10808 s genericMarker b inst inst_1 hb (ec53842_526_1_10682 s b inst)

private theorem ec53842_526_1_10970 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6355 ec53842_526_1_6368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6355 ec53842_526_1_6368 Bool.true Bool.true (ec53842_526_1_10969 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_10979 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5783 ec53842_526_1_6234) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10735 s genericMarker p (ec53842_526_1_10805 s p)

private theorem ec53842_526_1_10996 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6054 ec53842_526_1_6114) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10790 s genericMarker p (ec53842_526_1_10839 s genericMarker p)

private theorem ec53842_526_1_10998 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6249 ec53842_526_1_6287) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10754 s p (ec53842_526_1_10854 s p)

private theorem ec53842_526_1_11004 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5935 ec53842_526_1_6212) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10858 s p (ec53842_526_1_10850 s p)

private theorem ec53842_526_1_11005 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6294 ec53842_526_1_6345) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6294 ec53842_526_1_6345 Bool.true Bool.false (ec53842_526_1_11004 s p)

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
  fun (s : Nat) (B : Real) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11048 s B) (ec53842_526_1_11049 s B) h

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
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ ec53842_526_1_10960 s genericMarker B hB fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_526_1_11022 s B) (ec53842_526_1_11049 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (Nat.add ec53842_526_1_5758 ec53842_526_1_6129) (ec53842_526_1_7900 s ec53842_526_1_5758 ec53842_526_1_6129 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_4603 ec53842_526_1_5120 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_3873 ec53842_526_1_1832 Bool.true Bool.true (ec53842_526_1_7888 s ec53842_526_1_3720 Bool.true (nat_lit 24) (ec53842_526_1_7896 s ec53842_526_1_3673 (ec53842_526_1_6523 s) ec53842_526_1_2037 ec53842_526_1_2170 (ec53842_526_1_7869 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)) (ec53842_526_1_8968 s) (ec53842_526_1_7391 s genericMarker))) (ec53842_526_1_7888 s ec53842_526_1_1684 Bool.true (nat_lit 950706258875943199072518024050769919) (ec53842_526_1_7896 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7879 s)) (ec53842_526_1_9139 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_7900 s ec53842_526_1_3359 ec53842_526_1_4121 Bool.true Bool.false (ec53842_526_1_7888 s ec53842_526_1_3210 Bool.true (nat_lit 262143) (ec53842_526_1_7896 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1817 ec53842_526_1_1623 (ec53842_526_1_7889 s ec53842_526_1_1638 ec53842_526_1_1660 (nat_lit 100) (ec53842_526_1_7869 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s))) (ec53842_526_1_7918 s (nat_lit 70) (ec53842_526_1_9139 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_7888 s ec53842_526_1_4025 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7879 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2371 ec53842_526_1_2458 (ec53842_526_1_7889 s (ec53842_526_1_6523 s) ec53842_526_1_2230 (nat_lit 30000) (ec53842_526_1_7869 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s))) (ec53842_526_1_7875 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)) (ec53842_526_1_6959 s))))) (ec53842_526_1_7900 s ec53842_526_1_5409 ec53842_526_1_5834 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_3798 ec53842_526_1_4683 Bool.false Bool.true (ec53842_526_1_7888 s ec53842_526_1_3618 Bool.false (nat_lit 24) (ec53842_526_1_7904 s ec53842_526_1_1905 ec53842_526_1_3673 ec53842_526_1_2024 ec53842_526_1_2073 (ec53842_526_1_7889 s ec53842_526_1_1804 ec53842_526_1_1925 (nat_lit 1048576) (ec53842_526_1_7869 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s))) (ec53842_526_1_7875 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)) ec53842_526_1_6110)) (ec53842_526_1_7888 s ec53842_526_1_4600 Bool.true (nat_lit 786405785574) (ec53842_526_1_7896 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2497 ec53842_526_1_3440 (ec53842_526_1_7889 s (ec53842_526_1_6726 s) ec53842_526_1_2393 (nat_lit 65536) (ec53842_526_1_7869 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s))) (ec53842_526_1_7937 s ec53842_526_1_512 ec53842_526_1_2170 ec53842_526_1_1629 (ec53842_526_1_8968 s) (ec53842_526_1_7918 s (nat_lit 1048576) (ec53842_526_1_9139 s))) (ec53842_526_1_7727 s genericMarker)))) (ec53842_526_1_7900 s ec53842_526_1_4540 ec53842_526_1_5365 Bool.false Bool.true (ec53842_526_1_7888 s ec53842_526_1_4436 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7879 s) (ec53842_526_1_6723 s) (ec53842_526_1_6631 s) ec53842_526_1_1765 ec53842_526_1_3607 (ec53842_526_1_7869 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)) (ec53842_526_1_7937 s ec53842_526_1_1804 ec53842_526_1_2170 ec53842_526_1_1892 (ec53842_526_1_8968 s) (ec53842_526_1_7875 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s))) (ec53842_526_1_7028 s (ec53842_526_1_6624 s (ec53842_526_1_11053 s genericMarker) ec53842_526_1_6342)))) (ec53842_526_1_7900 s ec53842_526_1_3675 ec53842_526_1_4583 Bool.true Bool.false (ec53842_526_1_7888 s ec53842_526_1_3584 Bool.true (nat_lit 51537889563443199) (ec53842_526_1_7896 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1622 ec53842_526_1_2368 (ec53842_526_1_7889 s ec53842_526_1_335 ec53842_526_1_1528 (nat_lit 18446744073709551616) (ec53842_526_1_7869 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100)) (ec53842_526_1_9127 s))) (ec53842_526_1_7875 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s)) (ec53842_526_1_11075 s genericMarker))) (ec53842_526_1_7888 s ec53842_526_1_4502 Bool.false (nat_lit 26214399) (ec53842_526_1_7904 s (ec53842_526_1_6650 s) (ec53842_526_1_6887 s) ec53842_526_1_2457 ec53842_526_1_3305 (ec53842_526_1_7869 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)) (ec53842_526_1_7884 s (ec53842_526_1_6723 s) ec53842_526_1_1796 ec53842_526_1_1725 ec53842_526_1_1772 (ec53842_526_1_7875 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)) (ec53842_526_1_7902 s ec53842_526_1_1638 ec53842_526_1_1642 (nat_lit 1) (ec53842_526_1_7875 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s)))) (ec53842_526_1_6604 s (ec53842_526_1_6500 s) (ec53842_526_1_6941 s (ec53842_526_1_11053 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (Nat.add ec53842_526_1_6223 ec53842_526_1_6277) (ec53842_526_1_6502 s) (ec53842_526_1_6663 s) ec53842_526_1_3339 (Nat.mul (nat_lit 2) ec53842_526_1_2383) (ec53842_526_1_9284 s B) (ec53842_526_1_11066 s B (ec53842_526_1_6500 s) ec53842_526_1_2383 (nat_lit 2) (ec53842_526_1_11083 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B))) (nat_lit 49) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10530 s B (ec53842_526_1_11061 s B ec53842_526_1_6075 ec53842_526_1_6107 Bool.true Bool.true (ec53842_526_1_11061 s B ec53842_526_1_4539 ec53842_526_1_5910 Bool.true Bool.true (ec53842_526_1_11068 s B ec53842_526_1_4467 Bool.true (nat_lit 99) (ec53842_526_1_11079 s B (ec53842_526_1_11055 s B) (ec53842_526_1_11071 s B) ec53842_526_1_2982 ec53842_526_1_2704 (ec53842_526_1_11083 s B ec53842_526_1_1192 (ec53842_526_1_11055 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)) (ec53842_526_1_11065 s B ec53842_526_1_733 (ec53842_526_1_11071 s B) (ec53842_526_1_7423 s) (ec53842_526_1_11063 s B)) (ec53842_526_1_6928 s B (ec53842_526_1_11072 s B) (ec53842_526_1_11084 s B h) (ec53842_526_1_11085 s B hB)))) (ec53842_526_1_9980 s genericMarker B hB)) (ec53842_526_1_11061 s B ec53842_526_1_5435 ec53842_526_1_5751 Bool.false Bool.true (ec53842_526_1_11068 s B ec53842_526_1_5406 Bool.false (nat_lit 99) (ec53842_526_1_8605 s B (ec53842_526_1_11080 s B) (ec53842_526_1_6840 s B) ec53842_526_1_3378 ec53842_526_1_4820 (ec53842_526_1_11083 s B ec53842_526_1_1647 (ec53842_526_1_11080 s B) (ec53842_526_1_11069 s B) (ec53842_526_1_11062 s B)) (ec53842_526_1_11082 s B (ec53842_526_1_6510 s) (ec53842_526_1_6445 B) ec53842_526_1_3459 ec53842_526_1_3182 (ec53842_526_1_11065 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)) (ec53842_526_1_11065 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B))) (ec53842_526_1_7598 s B hB))) (ec53842_526_1_11061 s B ec53842_526_1_4302 ec53842_526_1_5236 Bool.true Bool.false (ec53842_526_1_11068 s B ec53842_526_1_4194 Bool.true (nat_lit 6442450943999999) (ec53842_526_1_11079 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2403 ec53842_526_1_2908 (ec53842_526_1_11066 s B ec53842_526_1_335 ec53842_526_1_2239 (nat_lit 18446744073709551616) (ec53842_526_1_11083 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475368975085586025587033899021110800)) (ec53842_526_1_9507 s B))) (ec53842_526_1_11065 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B)) (ec53842_526_1_11075 s genericMarker))) (ec53842_526_1_11068 s B ec53842_526_1_5195 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8596 s B) (ec53842_526_1_11071 s B) (ec53842_526_1_6784 s B ec53842_526_1_1796) ec53842_526_1_2792 ec53842_526_1_4598 (ec53842_526_1_11083 s B ec53842_526_1_733 (ec53842_526_1_11071 s B) (ec53842_526_1_7423 s) (ec53842_526_1_11063 s B)) (ec53842_526_1_11082 s B (ec53842_526_1_11080 s B) ec53842_526_1_1796 ec53842_526_1_3386 ec53842_526_1_2683 (ec53842_526_1_11065 s B ec53842_526_1_1647 (ec53842_526_1_11080 s B) (ec53842_526_1_11069 s B) (ec53842_526_1_11062 s B)) (ec53842_526_1_8599 s B ec53842_526_1_1638 ec53842_526_1_2544 (nat_lit 1) (ec53842_526_1_11065 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B)))) (ec53842_526_1_316 (ec53842_526_1_11072 s B) (ec53842_526_1_11076 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11056 s B) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11056 s B) (ec53842_526_1_11085 s B hB)) (ec53842_526_1_11084 s B h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (Nat.add ec53842_526_1_2512 ec53842_526_1_4354) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_11076 s B)) ec53842_526_1_1405 (Nat.mul (nat_lit 2) ec53842_526_1_1124) (ec53842_526_1_11067 s B) (ec53842_526_1_11073 s B (ec53842_526_1_11076 s B) ec53842_526_1_1124 (nat_lit 2) (ec53842_526_1_11074 s B ec53842_526_1_110 (ec53842_526_1_11076 s B) (ec53842_526_1_11058 s B) (ec53842_526_1_11059 s B))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_11081 s B ec53842_526_1_2512 ec53842_526_1_4354 Bool.true Bool.true (ec53842_526_1_11060 s B (ec53842_526_1_11056 s B) (ec53842_526_1_11072 s B) ec53842_526_1_1350 ec53842_526_1_1405 (ec53842_526_1_11074 s B ec53842_526_1_203 (ec53842_526_1_11056 s B) (ec53842_526_1_11054 s B) (ec53842_526_1_11064 s B)) (ec53842_526_1_11067 s B) (ec53842_526_1_11084 s B h)) (ec53842_526_1_11081 s B ec53842_526_1_3271 ec53842_526_1_2229 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_11078 s B) ec53842_526_1_3109 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_11078 s B) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B)) ec53842_526_1_1421 ec53842_526_1_1973 (ec53842_526_1_11074 s B ec53842_526_1_455 (ec53842_526_1_11072 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_11078 s B) (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B) ec53842_526_1_885 ec53842_526_1_1106 (ec53842_526_1_11057 s B (nat_lit 1) (ec53842_526_1_11077 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_11070 s B)) (ec53842_526_1_11057 s B ec53842_526_1_110 (ec53842_526_1_11076 s B) (ec53842_526_1_11058 s B) (ec53842_526_1_11059 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B)))) (ec53842_526_1_11060 s B (ec53842_526_1_11022 s B) (ec53842_526_1_11056 s B) ec53842_526_1_1138 ec53842_526_1_1283 (ec53842_526_1_11073 s B (ec53842_526_1_11077 s B) ec53842_526_1_971 (nat_lit 2) (ec53842_526_1_11074 s B (nat_lit 1) (ec53842_526_1_11077 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_11070 s B))) (ec53842_526_1_11057 s B ec53842_526_1_203 (ec53842_526_1_11056 s B) (ec53842_526_1_11054 s B) (ec53842_526_1_11064 s B)) h_1))))))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11087 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7566 s B (ec53842_526_1_6750 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) (ec53842_526_1_11086 s genericMarker B hB)

private theorem ec53842_526_1_11088 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B)) (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) (@id (@Eq Prop (ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B)) (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) (@ec53842_526_1_117 (ec53842_526_1_7163 s p B) (ec53842_526_1_7566 s B) (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) (@ec53842_526_1_178 (ec53842_526_1_7107 s p B) (ec53842_526_1_7557 s B) ec53842_526_1_16 (@ec53842_526_1_29 (ec53842_526_1_6953 s p B) (ec53842_526_1_7461 s B) (@ec53842_526_1_170 (ec53842_526_1_6873 s p B) (ec53842_526_1_7401 s B) ec53842_526_1_383 (@ec53842_526_1_91 (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) (ec53842_526_1_6653 s) (ec53842_526_1_8263 s B))) (ec53842_526_1_6486 s B))) (ec53842_526_1_7503 s B))) (ec53842_526_1_11087 s genericMarker B hB)

private theorem ec53842_526_1_11098 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6294 ec53842_526_1_6345) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_11005 s p (ec53842_526_1_10998 s p)

private theorem ec53842_526_1_11099 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6382 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6373 ec53842_526_1_6382 Bool.true Bool.true (ec53842_526_1_11098 s p)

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
  fun (s : Nat) (b : Type) (inst : Fintype b) (h : Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11103 s b inst) (ec53842_526_1_6763 s) h

private theorem ec53842_526_1_11110 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) (h : Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (Nat.add ec53842_526_1_6355 ec53842_526_1_6368) (ec53842_526_1_10970 s genericMarker b inst inst_1 hb (ec53842_526_1_10898 s b inst (ec53842_526_1_10748 s genericMarker b inst (ec53842_526_1_8724 s b inst ec53842_526_1_5863 ec53842_526_1_6025 Bool.false Bool.true (ec53842_526_1_11104 s b inst ec53842_526_1_5846 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_11105 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11101 b inst) (ec53842_526_1_6794 s)) ec53842_526_1_4322 ec53842_526_1_5444 (ec53842_526_1_11108 s b inst ec53842_526_1_2414 (ec53842_526_1_11105 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)) (ec53842_526_1_8734 s b inst (ec53842_526_1_11101 b inst) (ec53842_526_1_6794 s) ec53842_526_1_4379 ec53842_526_1_4285 (ec53842_526_1_11102 s b inst ec53842_526_1_2493 (ec53842_526_1_11101 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)) (ec53842_526_1_9509 s b inst)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53842_526_1_6569 b inst) (ec53842_526_1_6602 s)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11103 s b inst) (ec53842_526_1_11107 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53842_526_1_6602 s) ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1 (ec53842_526_1_11109 s b inst h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec53842_526_1_11103 s b inst) (ec53842_526_1_11107 s b inst) (ec53842_526_1_6938 s b inst)))))) (ec53842_526_1_10261 s b inst inst_1 (ec53842_526_1_11104 s b inst ec53842_526_1_5317 Bool.true (nat_lit 127) (ec53842_526_1_8733 s b inst (ec53842_526_1_6931 s) (ec53842_526_1_11106 s b inst) ec53842_526_1_4233 ec53842_526_1_3961 (ec53842_526_1_11108 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)) (ec53842_526_1_11102 s b inst ec53842_526_1_1534 (ec53842_526_1_11106 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) (ec53842_526_1_11109 s b inst h) ((ec53842_526_1_7078 s).1 (ec53842_526_1_7658 s)))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11111 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Classical.byContradiction (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) (ec53842_526_1_11110 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_11112 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Eq.mpr (ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s)) (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) (@id (@Eq Prop (ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s)) (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) (@ec53842_526_1_117 (ec53842_526_1_6950 s p B b inst) (ec53842_526_1_7037 s b inst) (ec53842_526_1_6558 s) (ec53842_526_1_6763 s) (@ec53842_526_1_178 (ec53842_526_1_6882 s p B b inst) (ec53842_526_1_6981 s b inst) ec53842_526_1_16 (ec53842_526_1_7699 s p B b inst)) (ec53842_526_1_7672 s))) (ec53842_526_1_11111 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_11299 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p

private theorem ec53842_526_1_11300 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p

private theorem ec53842_526_1_11301 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6996 s p) → @LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7649 s p

private theorem ec53842_526_1_11302 :
    ∀ (s : Nat) (p : Nat.Primes), Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) → @LT.lt Real Real.instLT (ec53842_526_1_6727 s) (ec53842_526_1_7573 s p) :=
  fun (s : Nat) (p : Nat.Primes) (h : Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_7573 s p) (ec53842_526_1_6727 s) h

private theorem ec53842_526_1_11303 :
    ∀ (s : Nat) (p : Nat.Primes), Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11298 s p) :=
  fun (s : Nat) (p : Nat.Primes) (h : Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6727 s) (ec53842_526_1_11298 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6727 s) (ec53842_526_1_6742 s)) (ec53842_526_1_11302 s p h)

private theorem ec53842_526_1_11304 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (h : Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (Nat.add ec53842_526_1_3266 ec53842_526_1_5144) (ec53842_526_1_7644 s ec53842_526_1_3266 ec53842_526_1_5144 Bool.true Bool.true (ec53842_526_1_7644 s ec53842_526_1_2179 ec53842_526_1_1367 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7632 s) (ec53842_526_1_6694 s) (ec53842_526_1_6523 s) ec53842_526_1_1155 ec53842_526_1_1259 (ec53842_526_1_7637 s ec53842_526_1_165 (ec53842_526_1_6694 s) ec53842_526_1_960 (ec53842_526_1_8620 s)) (ec53842_526_1_8622 s) (ec53842_526_1_355 (ec53842_526_1_6544 s) (ec53842_526_1_140 s) ((ec53842_526_1_6898 s).1 (ec53842_526_1_7479 s genericMarker)) (ec53842_526_1_10356 s p (ec53842_526_1_11099 s p (ec53842_526_1_11299 s p ec53842_526_1_6349 ec53842_526_1_6354 Bool.true Bool.true (ec53842_526_1_11299 s p ec53842_526_1_6255 ec53842_526_1_6292 Bool.true Bool.true (ec53842_526_1_10086 s p (ec53842_526_1_11299 s p ec53842_526_1_5505 ec53842_526_1_5913 Bool.true Bool.false (ec53842_526_1_11300 s p ec53842_526_1_5481 Bool.true (nat_lit 499) (ec53842_526_1_10327 s p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6727 s) (ec53842_526_1_11298 s p) (ec53842_526_1_11302 s p h) (ec53842_526_1_6742 s)))) (ec53842_526_1_11300 s p ec53842_526_1_5907 Bool.false (nat_lit 499) (ec53842_526_1_10583 s p ((ec53842_526_1_11301 s p).2.2.2.2.1 (ec53842_526_1_11303 s p h)))))) (ec53842_526_1_10979 s genericMarker p)) (ec53842_526_1_11299 s p ec53842_526_1_6305 ec53842_526_1_6275 Bool.true Bool.true (ec53842_526_1_10292 s genericMarker p (ec53842_526_1_11299 s p ec53842_526_1_6023 ec53842_526_1_5836 Bool.false Bool.true (ec53842_526_1_11300 s p ec53842_526_1_6017 Bool.false (nat_lit 499) (ec53842_526_1_10163 s p (ec53842_526_1_7499 s p ((ec53842_526_1_7279 s p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_11297 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11297 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11297 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_2410 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_6948 s p (ec53842_526_1_2410 s)).2.2.2.2.2.2.1 ((ec53842_526_1_6540 s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 ec53842_526_1_6338))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11298 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7259 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11298 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11301 s p).1 (ec53842_526_1_7677 s p)) (ec53842_526_1_11303 s p h))))) (ec53842_526_1_753 (ec53842_526_1_7220 s) (ec53842_526_1_1374 ec53842_526_1_3343) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) (nat_lit 0) ec53842_526_1_877 (ec53842_526_1_7339 s) (ec53842_526_1_8174 s) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7361 s ec53842_526_1_1298 ec53842_526_1_3343 Bool.false Bool.true (ec53842_526_1_7354 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (nat_lit 0) ec53842_526_1_1202 (ec53842_526_1_7357 s) (ec53842_526_1_7898 s) (ec53842_526_1_6626 s)) (ec53842_526_1_7361 s ec53842_526_1_865 ec53842_526_1_2657 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7277 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 (nat_lit 0) ec53842_526_1_689 (ec53842_526_1_7357 s) (ec53842_526_1_8362 s) ec53842_526_1_3672) (ec53842_526_1_8964 s)))))))) (ec53842_526_1_10667 s p))) (ec53842_526_1_10996 s genericMarker p))))))) (ec53842_526_1_7655 s ec53842_526_1_1227 Bool.true (nat_lit 301022529084042664240742399) (ec53842_526_1_7651 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_798 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7632 s)) (ec53842_526_1_8798 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_7644 s ec53842_526_1_2304 ec53842_526_1_4649 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7632 s) (ec53842_526_1_6722 s) (ec53842_526_1_6694 s) ec53842_526_1_1379 ec53842_526_1_1122 (ec53842_526_1_7652 s (ec53842_526_1_6523 s) ec53842_526_1_1336 (nat_lit 250) (ec53842_526_1_7637 s ec53842_526_1_246 (ec53842_526_1_6523 s) (ec53842_526_1_6980 s) (ec53842_526_1_8247 s))) (ec53842_526_1_7631 s ec53842_526_1_165 (ec53842_526_1_6694 s) ec53842_526_1_960 (ec53842_526_1_8620 s)) (ec53842_526_1_6963 s)) (ec53842_526_1_7644 s ec53842_526_1_3502 ec53842_526_1_2563 Bool.true Bool.true (ec53842_526_1_7655 s ec53842_526_1_3379 Bool.true (nat_lit 248) (ec53842_526_1_7651 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_1540 ec53842_526_1_2202 (ec53842_526_1_7652 s (ec53842_526_1_6726 s) ec53842_526_1_1384 (nat_lit 65536) (ec53842_526_1_7637 s ec53842_526_1_448 (ec53842_526_1_6726 s) (ec53842_526_1_7349 s) (ec53842_526_1_7633 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7632 s) (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1259 ec53842_526_1_1171 (ec53842_526_1_8622 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7632 s) ec53842_526_1_335 ec53842_526_1_798 (nat_lit 1048576) (ec53842_526_1_8798 s))) (ec53842_526_1_7805 s genericMarker))) (ec53842_526_1_7655 s ec53842_526_1_2297 Bool.true (nat_lit 16318463) (ec53842_526_1_7651 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1114 ec53842_526_1_1401 (ec53842_526_1_7652 s ec53842_526_1_335 ec53842_526_1_869 (nat_lit 18446744073709551616) (ec53842_526_1_7637 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1204090116336170658072626156)) (ec53842_526_1_8706 s))) (ec53842_526_1_7631 s ec53842_526_1_448 (ec53842_526_1_6726 s) (ec53842_526_1_7349 s) (ec53842_526_1_7633 s)) (ec53842_526_1_9261 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11305 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_7590 s p (ec53842_526_1_6727 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ @Classical.byContradiction (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) (ec53842_526_1_11304 s genericMarker p)

private theorem ec53842_526_1_11306 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_7157 s p (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (ec53842_526_1_6534 s p B)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ @Eq.mpr (ec53842_526_1_7157 s p (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (ec53842_526_1_6534 s p B))) (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) (@id (@Eq Prop (ec53842_526_1_7157 s p (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (ec53842_526_1_6534 s p B))) (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) (@ec53842_526_1_9 (ec53842_526_1_7157 s p) (ec53842_526_1_7590 s p) (@ec53842_526_1_178 (ec53842_526_1_7094 s p) (ec53842_526_1_7573 s p) ec53842_526_1_16 (@ec53842_526_1_104 (ec53842_526_1_6879 s p) (ec53842_526_1_7048 s p) (ec53842_526_1_6530 s p) (ec53842_526_1_7187 s p) (@ec53842_526_1_170 (ec53842_526_1_6770 s p) (ec53842_526_1_6996 s p) ec53842_526_1_634 (@ec53842_526_1_29 (ec53842_526_1_6594 s p) (ec53842_526_1_6833 s p) (@ec53842_526_1_170 (ec53842_526_1_6485 s p) (ec53842_526_1_6764 s p) ec53842_526_1_473 (@ec53842_526_1_80 (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_140 (ec53842_526_1_7040 s p))) (ec53842_526_1_2410 s))) (ec53842_526_1_8103 s p))) (ec53842_526_1_6727 s))) (ec53842_526_1_11305 s genericMarker p)

private theorem ec53842_526_1_11424 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11423 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11306 s genericMarker p B)

private theorem ec53842_526_1_11425 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11424 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11088 s genericMarker p B hB)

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

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Theorems
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic independence and regulators of p-adic logarithms -/

section

theorem OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldScales :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep

theorem OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled_oai :
    OAI.NumberTheory.Transcendence.LoopD.WorldLaw :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled_oai := @OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled_oai
