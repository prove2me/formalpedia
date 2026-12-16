-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.log_radical_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:53.173165+00:00
-- url     : https://prove2.me/submissions/0ce4f7b8-8ebf-4570-b334-0702e360d6a9

import Lean
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Monoid.ToMulBot
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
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
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_3d.hex_0e.Def_ABCEffective
import Definitions.hex_bf.hex_e6.Def_ABCRadical
import Definitions.hex_cb.hex_33.Def_OAIQ842AE018
import Theorems.hex_a3.hex_9b.Thm_OAI_NumberTheory_ABC_Cost_Data_height_bound_q842
import Theorems.hex_e6.hex_df.Thm_OAI_NumberTheory_ABC_Cost_Data_layout_supp_q842
import Theorems.hex_c6.hex_f8.Thm_OAI_NumberTheory_ABC_Cost_Scene_sites_nonempty_q842
import Theorems.hex_53.hex_3f.Thm_OAI_NumberTheory_ABC_Cost_boundSpec_q842
import Theorems.hex_9c.hex_21.Thm_OAI_NumberTheory_ABC_Cost_price_jump_q842
import Theorems.hex_21.hex_eb.Thm_OAI_NumberTheory_ABC_Cost_prices_q842
import Theorems.hex_41.hex_db.Thm_OAI_NumberTheory_ABC_Decoder_simple_add_q842
import Theorems.hex_1e.hex_f5.Thm_OAI_NumberTheory_ABC_Effective_Assembly_criterion_of_transport_q842
import Theorems.hex_da.hex_58.Thm_OAI_NumberTheory_ABC_Effective_Fold_Pad_canMove_q842
import Theorems.hex_9b.hex_95.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_realize_q842
import Theorems.hex_df.hex_7f.Thm_OAI_NumberTheory_ABC_Effective_Fold_exists_pad_q842
import Theorems.hex_fe.hex_2e.Thm_OAI_NumberTheory_ABC_Effective_Params_H_pos_q842
import Theorems.hex_52.hex_44.Thm_OAI_NumberTheory_ABC_Effective_Params_X_pos_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_63.hex_a1.Thm_OAI_NumberTheory_ABC_Effective_Params_k_le_X_q842
import Theorems.hex_98.hex_c5.Thm_OAI_NumberTheory_ABC_Effective_Params_one_le_X_q842
import Theorems.hex_b1.hex_b7.Thm_OAI_NumberTheory_ABC_Effective_Params_prime_q842
import Theorems.hex_35.hex_d6.Thm_OAI_NumberTheory_ABC_Effective_Params_primes_card_q842
import Theorems.hex_26.hex_f7.Thm_OAI_NumberTheory_ABC_Effective_Params_s_le_k_q842
import Theorems.hex_c7.hex_2f.Thm_OAI_NumberTheory_ABC_Effective_Price_height_gap_q842
import Theorems.hex_81.hex_9e.Thm_OAI_NumberTheory_ABC_Effective_Price_tall_height_q842
import Theorems.hex_2d.hex_2b.Thm_OAI_NumberTheory_ABC_Effective_Price_transfer_cost_le_card_primes_q842
import Theorems.hex_6a.hex_86.Thm_OAI_NumberTheory_ABC_Effective_Price_transfer_q842
import Theorems.hex_c1.hex_55.Thm_OAI_NumberTheory_ABC_Effective_Rational_log_radical_bound_of_nonvanishing_q842
import Theorems.hex_1f.hex_d7.Thm_OAI_NumberTheory_ABC_Scale_N_pos_q842
import Theorems.hex_61.hex_33.Thm_OAI_NumberTheory_ABC_Scale_mstar_le_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842
import Theorems.hex_8e.hex_c9.Thm_OAI_NumberTheory_ABC_Transport_EvenFibers_comp_q842
import Theorems.hex_e5.hex_ab.Thm_OAI_NumberTheory_ABC_Transport_EvenFibers_exists_of_dvd_q842
import Theorems.hex_dd.hex_4d.Thm_OAI_NumberTheory_ABC_Transport_EvenFibers_fst_q842
import Theorems.hex_13.hex_2d.Thm_OAI_NumberTheory_ABC_Transport_EvenFibers_snd_q842
import Theorems.hex_1d.hex_35.Thm_OAI_NumberTheory_ABC_Transport_Routing_Shuttle_enlarge_q842
import Theorems.hex_73.hex_af.Thm_OAI_NumberTheory_ABC_Transport_Routing_Shuttle_trans_same_q842
import Theorems.hex_45.hex_34.Thm_OAI_NumberTheory_ABC_Transport_boxTheorems_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_e7.hex_af.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLt_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_98.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_2c.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLt_q842

section
-- module Solutions.OAIQ842AE.ABC_ScaleBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
instance instNeZeroNatMstar : NeZero σ.mstar := ⟨σ.mstar_pos_q842.ne'⟩
instance instNeZeroNatN_1 : NeZero σ.N := ⟨σ.N_pos_q842.ne'⟩

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ842AE.ABC_Assembly_Setup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Making the advance choices
-/

section

namespace OAI.NumberTheory.ABC

open Real Filter

variable {σ : Scale}

namespace Assembly

/-- Put a scale on our geometric grid. -/
theorem exists_grid_scale {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

end Assembly
end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_Stack
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack tensors

Definitions for §§11–12. We use one fixed tag space for all stacks
(the product of labels with alternatives) and zero padding, including
for the distinguished block C.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

/-! ## Basic lemmas -/

lemma stack_apply (z : d.Blocks) (a x i l y c b r) :
    d.stack z ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
      else 0 := rfl

/-- Entry rule after embedding into K or reducing. -/
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : A)) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, apply_ite f, map_mul, map_prod,
    map_intCast, map_zero]

end Cost.Data
end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_MarkedTools
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tools for pricing marked tensors

Three short tools independent of the specific geometry:

* pigeonhole an index with tiny price increment;
* bound entry absolute values using the distinguished position;
* bound price using a single local restriction.
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Finset
open Real (exp)

lemma markedTensor_pigeonhole {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : exp (1000*x) ≤ N)
    (f : ℕ → ℝ) (hf : f N - f 1 ≤ 100*x) :
    ∃ i : Fin N, 1 ≤ i.val ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ 2 * exp (100*x) →
      k * f (i.val+1) ≤ k * f i.val + 1 := by
  have hnx : (1 : ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith : 0 < 1000*x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn : 1 < N := by exact_mod_cast hnx
  have hxp : 1 ≤ exp (100*x) := Real.one_le_exp (by linarith)
  have h : (∑ i ∈ Ico 1 N, 2 * exp (100*x) * (f (i+1) - f i)) ≤
      ∑ _i ∈ Ico 1 N, (1 : ℝ) := by
    rw [← mul_sum, sum_Ico_sub _ hn.le, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub hn.le, Nat.cast_one]
    calc
      _ ≤ 2 * exp (100*x) * (100*x) := by gcongr
      _ = (200*x + 1) * exp (100*x) - exp (100*x) := by ring
      _ ≤ exp (900*x) * exp (100*x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add, show 900*x + 100*x = 1000*x by ring]
        gcongr
  obtain ⟨i,hi,hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip,hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i+1) - f i) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one


end OAI.NumberTheory.ABC.Cost
end

section
-- module Solutions.OAIQ842AE.ABC_ScaleLogs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Log bounds for scale parameters. -/

namespace OAI.NumberTheory.ABC.Scale

open Real (exp log)

section

variable (σ : Scale)

lemma one_le_S : 1 ≤ σ.S := σ.S_gt_one.le
lemma one_le_B : 1 ≤ σ.B := one_le_pow₀ σ.one_le_S
lemma one_le_nB : 1 ≤ σ.n * σ.B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B

end

end OAI.NumberTheory.ABC.Scale
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_FinalNumbers
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The contradiction in numbers

Set Δ = n S^120. All comparisons of costs will be relative to the
following reference level:
stack benchmark P + packet-wire cost + wire cost AT * log m
(m distinguished-position choices).

* Ideal: loss ≤ 3Δ on stack, gain ≥ 10Δ from the AMT bonus over
  wire cost.
* Actual test: no loss on stack, additional wire cost ≤ Δ (ambient
  space instead of packet).
* Errors: saving n S^180 overwhelms even paying for m at full width
  instead of AT.
* Marked tensor fee, binary sums and recovery toll: small.
-/

namespace OAI.NumberTheory.ABC.Cost

/-- A price range of at most `3 * σ.n * σ.S ^ 120` forces a small increment.
Apply the classical pigeonhole estimate to twice the price. -/
lemma small_step {σ : Scale} (f : ℕ → ℝ)
    (bd : f σ.N - f 1 ≤ 3 * σ.n * σ.S ^ 120) :
    ∃ i : Fin σ.N, 1 ≤ i.val ∧ f (i.val + 1) ≤ f i.val + 1 / (2 * σ.mstar) := by
  have hs := σ.one_le_S
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos_q842
  obtain ⟨i, hi, step⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j => 2 * f j) (by
      calc
        _ ≤ 6 * σ.n * σ.S ^ 120 := by linear_combination 2 * bd
        _ ≤ 100 * (σ.n * σ.B) := by rw [← mul_assoc]; unfold Scale.B; gcongr <;> norm_num)
  specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le_q842)
  refine ⟨i, hi, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination step

end OAI.NumberTheory.ABC.Cost
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Tilt
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponentially tilted lattice points in a box

Put mass proportional to `exp(-energy / R)` on exponent vectors in a box; energy is additive
in these exponents, with a positive energy for each variable occurring in the box. This is a
product of independent truncated geometric distributions. We give two estimates for a
nonnegative linear statistic: its mean is bounded by the natural center given by complete
geometric series (`mean`), and its second moment about that center is bounded by the complete
geometric variance as soon as the box is large enough (`variance`). A direct finite summation
by parts proves both.

For counting problems with an adjustable cap on energy, the tilt is convenient: any real
function of positive tilted sum has positive unweighted sum on some energy sublevel set
(`sublevel`). These lemmas will replace the continuous simplex argument of `wit:count`.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ : Type*}

lemma exists_slice (s : Finset σ) (f v : σ → ℝ) (hv : ∀ x ∈ s, 0 ≤ v x)
    (hs : 0 < ∑ x ∈ s, v x * f x) :
    ∃ a ∈ s, 0 < ∑ x ∈ s with v a ≤ v x, f x := by
  induction s using Finset.strongInductionOn generalizing v with | _ s ih =>
  obtain ⟨b, hb, hmin⟩ := exists_min_image s v <| nonempty_iff_ne_empty.mpr <| by
    rintro rfl; simp at hs
  by_cases h : 0 < ∑ x ∈ s, f x
  · exact ⟨b, hb, by rwa [filter_true_of_mem hmin]⟩
  let t := s.filter fun x => v b < v x
  have hts : t ⊂ s :=
    ⟨filter_subset .., fun h' => lt_irrefl _ <| (mem_filter.mp <| h' hb).2⟩
  have hpos : 0 < ∑ x ∈ t, (v x - v b) * f x := by
    rw [sum_subset hts.1]
    · simpa only [sub_mul, sum_sub_distrib, ← mul_sum] using
        sub_pos.mpr <| lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (hv b hb) (not_lt.mp h)) hs
    · intro x hx hxt
      have hxb : v x = v b := le_antisymm
        (le_of_not_gt fun hl => hxt (mem_filter.mpr ⟨hx, hl⟩)) (hmin x hx)
      simp [hxb]
  obtain ⟨a, ha, ha'⟩ := ih t hts (fun x => v x - v b)
    (fun x hx => sub_nonneg.mpr (hmin x (hts.1 hx))) hpos
  simp only [sub_le_sub_iff_right] at ha'
  have hsli : s.filter (fun x => v a ≤ v x) = t.filter (fun x => v a ≤ v x) := by
    have := (mem_filter.mp ha).2
    ext; simp only [mem_filter, t]; grind
  exact ⟨a, hts.1 ha, by rwa [hsli]⟩

variable {energy w : σ → ℝ} {R : ℝ}

theorem sublevel {box : Finset (σ →₀ ℕ)} {f : (σ →₀ ℕ) → ℝ} (hR : 0 < R)
    (h : 0 < ∑ x ∈ box, mass energy R x * f x) :
    ∃ L, 0 < ∑ x ∈ box with weight energy x ≤ L, f x := by
  obtain ⟨a, -, ha⟩ := exists_slice box f (mass energy R) (fun _ _ => (Real.exp_pos _).le) h
  exact ⟨weight energy a, by simpa only [mass, Real.exp_le_exp, neg_le_neg_iff,
    div_le_div_iff_of_pos_right hR] using ha⟩

lemma μ_pos {e : ℝ} (hR : 0 < R) (he : 0 < e) : 0 < μ R e :=
  inv_pos.mpr <| sub_pos.mpr <| Real.one_lt_exp_iff.mpr <| div_pos he hR

lemma one_add {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e + 1 = μ R e * Real.exp (e / R) := by
  have h : 0 < Real.exp (e / R) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he hR))
  unfold μ
  linear_combination - inv_mul_cancel₀ h.ne'

lemma μ_le {e : ℝ} (hR : 0 < R) (he : 0 < e) : μ R e ≤ R / e := by
  rw [← inv_div]
  exact inv_anti₀ (div_pos he hR) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))

lemma le_μ {e : ℝ} (hR : 0 < R) (he : 0 < e) : R / e ≤ μ R e + 1 := by
  have hpos := μ_pos hR he
  rw [← inv_div, inv_le_iff_one_le_mul₀' (div_pos he hR)]
  have hr : (μ R e + 1) * Real.exp (-(e / R)) = μ R e := by
    rw [one_add hR he, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (μ R e + 1) * Real.add_one_le_exp (-(e / R)) + hr

lemma μ_var_le {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e * (μ R e + 1) ≤ 3 * (R / e) ^ 2 := by
  have he' := div_pos he hR
  have h : μ R e ≤ ((e / R) ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) <| by
      linear_combination Real.quadratic_le_exp_of_nonneg he'.le + he'.le
  rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div] at h
  linear_combination h + pow_le_pow_left₀ (μ_pos hR he).le (μ_le hR he) 2

lemma mass_step {i : σ} (x : σ →₀ ℕ) (hR : 0 < R) (he : 0 < energy i) :
    mass energy R (x + single i 1) * (μ R (energy i) + 1)
      = mass energy R x * μ R (energy i) := by
  rw [one_add hR he, mul_left_comm, mul_comm _ (μ R (energy i))]
  simp [mass, ← Real.exp_add, Finsupp.weight_single, add_div]

variable [DecidableEq σ] {N : σ →₀ ℕ}

/-- Telescope on rows of a box by pairing adjacent points. -/
lemma flux (i : σ) (g : (σ →₀ ℕ) → ℝ)
    (h0 : ∀ x, x i = 0 → g x = 0) (h1 : ∀ x, N i < x i → 0 ≤ g x) :
    ∑ x ∈ Iic N, g x ≤ ∑ x ∈ Iic N, g (x + single i 1) := by
  calc ∑ x ∈ Iic N, g x
    _ = ∑ x ∈ Iic N with x i ≠ 0, g x :=
      (sum_subset (filter_subset ..) fun x hx hx' => h0 x
        (not_ne_iff.mp fun h => hx' (mem_filter.mpr ⟨hx, h⟩))).symm
    _ = ∑ x ∈ Iic N with x + single i 1 ≤ N, g (x + single i 1) := by
      refine sum_bij' (fun x _ => x - single i 1) (fun x _ => x + single i 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, hix⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
          by simpa [Finsupp.sub_add_single_one_cancel hix] using hx⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2, by simp⟩
      · exact fun x hx => Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2
      · exact fun x _ => add_tsub_cancel_right x _
      · exact fun x hx => congrArg g (Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx hx' =>
        h1 _ <| lt_of_not_ge fun hi => hx' <| mem_filter.mpr ⟨hx, fun j => ?_⟩
      by_cases h : i = j
      · subst j; exact hi
      · simpa [h] using mem_Iic.mp hx j

/- The summation by parts in coordinate i. With m the model mean in that coordinate, we
write the summand as the difference of the flux g across adjacent edges; at the bottom
it is zero, at the top nonnegative by our boundary condition on the test function f. -/
lemma stein_at {i : σ} (hR : 0 < R) (he : 0 < energy i)
    (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ x, f (x + single i 1) = f x + d)
    (htop : ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * μ R (energy i) * (μ R (energy i) + 1)) ≤ 0 := by
  set m := μ R (energy i)
  have hm : 0 < m := μ_pos hR he
  let g (x : σ →₀ ℕ) := (mass energy R x * (m + 1)) * x i * (f x + d * m)
  have hg : ∑ x ∈ Iic N, (g x - g (x + single i 1)) ≤ 0 := by
    rw [sum_sub_distrib, sub_nonpos]
    refine flux i g (fun x hx => by simp [g, hx]) ?_
    intro x hx
    have := htop x hx
    unfold g mass
    positivity
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) hg
  dsimp only [g, m]
  rw [hadd, mass_step x hR he, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one]
  ring

variable {t : Finset σ}
variable (hN : N.support ⊆ t) (hR : 0 < R) (he : ∀ i ∈ t, 0 < energy i) (hw : ∀ i, 0 ≤ w i)
include hN hR he hw

/- Sum over the coordinates, weighted by w; below take f=1 or f equal to the statistic
minus its center. -/
lemma stein (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ i x, f (x + single i 1) = f x + d * w i)
    (htop : ∀ i ∈ t, 0 < w i → ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) * f x - d * varianceProxy t energy w R) ≤ 0 := by
  let I x i := mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * w i * μ R (energy i) * (μ R (energy i) + 1))
  suffices ∑ x ∈ Iic N, ∑ i ∈ t, w i * I x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans hN
    have hxw : weight w x = ∑ i ∈ t, (x i : ℝ) * w i := by
      simp [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ hxt]
    unfold center varianceProxy I
    rw [hxw, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  rw [← mul_sum]
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (stein_at hR (he i hi) f
    (mul_nonneg hd h.le) (hadd i) (htop i hi h))

theorem mean :
    ∑ x ∈ Iic N, mass energy R x * (weight w x - center t energy w R) ≤ 0 := by
  simpa using stein hN hR he hw (fun _ => 1) (le_refl 0) (by simp) (by simp)

theorem variance (hbox : ∀ i ∈ t, 0 < w i → center t energy w R ≤ N i * w i) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) ^ 2 - varianceProxy t energy w R) ≤ 0 := by
  have htop (i) (hi : i ∈ t) (hw' : 0 < w i) (x : σ →₀ ℕ) (hx : N i < x i) :
      0 ≤ weight w x - center t energy w R := by
    rw [Finsupp.weight_apply, sub_nonneg]
    refine (hbox i hi hw').trans ?_
    simp only [Finsupp.sum, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx.le) hw'.le) (single_le_sum (f := fun j => (x j : ℝ) * w j) (a := i) ?_ ?_)
    · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
    · exact Finsupp.mem_support_iff.mpr (by omega)
  simpa only [one_mul, pow_two] using stein hN hR he hw
    (fun x => weight w x - center t energy w R) zero_le_one
    (by simp [Finsupp.weight_single]; intros; ring) htop

end OAI.NumberTheory.ABC.Count.Tilt
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Concentration
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration of positive-slot degrees

The positive slots in one Witt vector have weights `p^j` and energies `j*p^j`.
On positive-slot monomials in a pair of independent vectors X and Y, tilt exponentially
as in `Tilt`. For a temperature R, the mean X-weight is at most

  M = ∑ⱼ pʲ / (exp(j pʲ / R) - 1) ≈ R ∑ⱼ 1/j,

with the second moment around M bounded by 3R² ∑ⱼ 1/j², even on a sufficiently large
finite box. Thanks to the two different scales, we can set the mean parameter in each
vector just below half the prescribed total degree D, while keeping the fluctuations
small compared with the gap.

Our output is a single linear inequality between the moments on a suitable *unweighted*
energy sublevel grid. In the count of linear conditions, the two terms will bound,
respectively, unknowns and conditions over each grid point.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)

section

lemma box_apply {s D : ℕ} (i : Slot s) :
    box s D i = if i.2.val = 0 then 0 else s * D := rfl

end

variable {s p D : ℕ} {ε R K : ℝ}

lemma slot_pos {j : Fin s} (hj : j ∈ slots s) : 0 < (j.val : ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hj).2

lemma mem_both {i : Slot s} : i ∈ both s ↔ 0 < i.2.val := by
  simp [both, slots]

lemma support_box : (box s D).support ⊆ both s := by
  intro i hi
  rw [mem_both, Nat.pos_iff_ne_zero]
  intro he
  exact Finsupp.mem_support_iff.mp hi (by simp [box_apply, he])

lemma wt_one_le (hp : 0 < p) (i : Slot s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr hp)

lemma wt_nonneg (i : Slot s) : 0 ≤ wt p i := by
  unfold wt
  positivity

lemma xWt_nonneg (i : Slot s) : 0 ≤ xWt p i :=
  ite_nonneg (wt_nonneg i) le_rfl

lemma energy_pos (hp : 0 < p) (i : Slot s) (hi : i ∈ both s) : 0 < energy p i :=
  mul_pos (Nat.cast_pos.mpr (mem_both.mp hi)) (lt_of_lt_of_le zero_lt_one (wt_one_le hp i))

lemma weight_energy_le (x : Exps s) :
    weight (energy p) x ≤ s * weight (wt p) x := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, energy]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (wt_nonneg i)) (Nat.cast_nonneg _)

lemma sum_slots (s : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ slots s, f j.val = ∑ j ∈ Ioo 0 s, f j := by
  refine sum_bij' (fun j _ => j.val) (fun j hj => ⟨j, (mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hj).1⟩
  all_goals intros; rfl

lemma log_le_H (hs : 2 ≤ s) : Real.log s ≤ H s := by
  have h := log_add_one_le_harmonic (s-1)
  have hset : Icc 1 (s-1) = Ioo 0 s := by
    ext
    rw [mem_Icc, mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc, Nat.sub_add_cancel (by omega), hset] at h
  push_cast at h
  simpa only [H, sum_slots s (fun j => (j:ℝ)⁻¹)] using h

lemma squares_le (s : ℕ) : ∑ j ∈ slots s, ((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  rw [sum_slots s (fun j => ((j:ℝ)^2)⁻¹)]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)

lemma center_X :
    center (both s) (energy p) (xWt p) R =
      ∑ j ∈ slots s, μ R (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val := by
  simp [center, both, sum_product, xWt, energy, wt]

lemma center_twice :
    center (both s) (energy p) (wt p) R = 2 * center (both s) (energy p) (xWt p) R := by
  rw [center_X]
  simp [center, both, sum_product, energy, wt, two_mul]

lemma center_upper (hp : 0 < p) (hR : 0 < R) :
    center (both s) (energy p) (xWt p) R ≤ R * H s := by
  rw [center_X, H, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (μ_le hR (mul_pos (slot_pos hj) hw)) hw.le
    _ = _ := by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]

lemma center_lower (hp : 0 < p) (hR : 0 < R) :
    R * H s ≤ center (both s) (energy p) (xWt p) R + s * (p:ℝ)^(s-1) := by
  rw [center_X, H, mul_sum]
  have hcard : ((slots s).card:ℝ) ≤ s := by
    exact_mod_cast (card_le_univ (slots s)).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ = R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
    _ ≤ (μ R (j.val * (p:ℝ)^j.val) + 1) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (le_μ hR (mul_pos (slot_pos hj) hw)) hw.le
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) (by omega))

lemma variance_upper (hp : 0 < p) (hR : 0 < R) :
    varianceProxy (both s) (energy p) (xWt p) R ≤ 6 * R^2 := by
  rw [varianceProxy, both, sum_product, Fin.sum_univ_two]
  simp only [xWt, energy, wt, ite_true, if_true, Fin.isValue, one_ne_zero, ite_false, if_false,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero, add_zero]
  rw [show 6 * R^2 = 3 * R^2 * 2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ 3 * (R / (j.val * (p:ℝ)^j.val))^2 * ((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (μ_var_le hR (mul_pos (slot_pos hj) hw)) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_div, div_mul_cancel₀ _ hw.ne']; ring

/-- Pass from tilted sum on a box to positive sum on a sublevel grid. We further cap the
energy at sD since the terms are nonpositive outside. -/
lemma of_temperature {M : ℝ} (hp : 0 < p) (hs : 2 ≤ s) (hR : 0 < R) (_hε : 0 < ε) (hK : 0 ≤ K)
    (hbig : 100 ≤ ε * D)
    (hM : M = center (both s) (energy p) (xWt p) R)
    (hlo : (1/2 - ε/8) * D ≤ M)
    (hhi : M ≤ D / 2)
    (hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2*M)) :
    ∃ L, Budget p s D ε K L M := by
  let V := varianceProxy (both s) (energy p) (xWt p) R
  change K * (16 * V) < _ at hmargin
  have hb (i : Slot s) (hi : i ∈ both s) (hp' : 0 < xWt p i) :
      center (both s) (energy p) (xWt p) R ≤ box s D i * xWt p i := by
    have hwi : 1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM, box_apply, ite_eq_right (mem_both.mp hi).ne', Nat.cast_mul]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from by omega)
    calc
      M ≤ D := hhi.trans (half_le_self (by positivity))
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice, ← hM] at hm
  have hv := Tilt.variance support_box hR (energy_pos hp) xWt_nonneg hb
  rw [← hM] at hv
  change ∑ x ∈ _, _ * (_ - V) ≤ _ at hv
  let g (x : Exps s) :=
    ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2)
  have hg : 0 < ∑ x ∈ Iic (box s D), mass (energy p) R x * g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ε * D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ K * 16) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_, mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx : 0 < mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x * hmargin
  obtain ⟨L, hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s * (D:ℝ)), ⟨hbig, min_le_right .., hlo, hhi, ?_⟩⟩
  apply hL.trans_le
  change ∑ x ∈ grid p s D L, g x ≤ ∑ x ∈ grid p s D _, g x
  apply sum_le_sum_of_subset_of_nonpos'
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_min_iff.mp (mem_filter.mp hx).2).1⟩
  · intro x hx hnot
    have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
      ⟨(mem_filter.mp hx).1, le_min (mem_filter.mp hx).2 ((weight_energy_le x).trans
        (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
    exact sub_nonpos.mpr <| le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
      (by positivity)

/-- Choose the tilt. The harmonic denominator grows without bound; the sum of inverse
squares is bounded. This yields the desired gap between mean level and dispersion. -/
theorem exists_budget (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, Budget p s D ε K L M := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround : 1000 * (s * (p:ℝ)^(s-1)) ≤ ε * D := by
    have hmin : 1000 ≤ ε * s := by
      have hl := Real.log_pos hs'
      have h := Real.quadratic_le_exp_of_nonneg hl.le
      rw [Real.exp_log (by positivity)] at h
      apply le_of_mul_le_mul_left _ hε
      linear_combination
        ε^2 * h + ε^2 * hl.le + sq_nonneg ε + hscale / 2 + 60 * hK + 1000 * hε'
    have hDr : (s:ℝ)^2 * (p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    linear_combination (s * (p:ℝ)^(s-1)) * hmin + ε * hDr
  have hbig : 100 ≤ ε * D :=
    (le_trans (by norm_num : (100:ℝ) ≤ 1000)
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
        (one_le_pow₀ hp')))).trans hround

  have hH : 0 < H s := (Real.log_pos hs').trans_le (log_le_H hs)
  let R := (1/2 - ε/10) * D / H s
  have hR : 0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH : R * H s = (1/2 - ε/10) * D := div_mul_cancel₀ _ hH.ne'
  let M := center (both s) (energy p) (xWt p) R
  have hMu : M ≤ (1/2 - ε/10) * D := hRH ▸ center_upper hp hR
  have hεD := mul_pos hε hD'
  have hlo : (1/2 - ε/8) * D ≤ M := by
    have hl : (1/2 - ε/10) * D ≤ M + s * (p:ℝ)^(s-1) := hRH ▸ center_lower hp hR
    linear_combination hl + hround / 1000 + 24 * hεD.le / 1000
  have hhi : M ≤ D / 2 := by linear_combination hMu + hεD.le / 10

  have hsmall : (ε * Real.log s) * R < ε * ((D : ℝ) / 2) := by
    calc
      _ ≤ ε * H s * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_H hs) hε.le) hR.le
      _ = ε * ((1/2 - ε/10) * D) := by rw [mul_assoc, mul_comm _ R, hRH]
      _ < _ := mul_lt_mul_of_pos_left (by linear_combination hεD / 10) hε
  have hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2 * M) := by
    calc
      _ ≤ K * (16 * (6 * R^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (variance_upper hp hR) (by norm_num)) hK'.le
      _ < _ := by
        have := Real.log_pos hs'
        have hsquare := pow_lt_pow_left₀ hsmall (by positivity) (by decide : 2 ≠ 0)
        linear_combination
          4 * R^2 * hscale / 5 + 4 * hsquare / 5 + 2 * (ε * D) * hMu
  obtain ⟨L, h⟩ := of_temperature hp hs hR hε hK'.le hbig rfl hlo hhi hmargin
  exact ⟨L, M, h⟩

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Encoding
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial count and packing violations

Having found an energy cutoff `L` with a favorable moment inequality, we allocate unknowns
and bound the number of coefficient extractions that will be needed per coordinate system.

We work with **exactly** homogeneous weight D (as opposed to all weights ≤ D). Each grid
point, that is, each positive-slot monomial of energy ≤ L, yields at least D − its weight
many potential monomials of this weight by distributing base powers. They give the
unknown coefficients.

On the other hand, even summing over all positive powers e we will have at most
16 x²/(ε D) violations over this grid point, where x is the deviation of its X-weight
from the mean parameter M. For each such violation we will need one coefficient extraction
(after change of coordinates and substitution of an e-th power). Indeed e ≤ 16 x/(ε D)
and a distance associated to the X base exponent fits in an interval of size x. From
homogeneity, e and the X base exponent determine the Y base exponent.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight single)

variable {s p : ℕ}

variable [NeZero s]

/-! ### Positive slots and base slots -/

lemma reconstruct (m : Exps s) : extendTerm (tailPart m) (m (0, 0)) (m (1, 0)) = m := by
  ext ⟨i, j⟩
  by_cases hj : j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [extendTerm, tailPart]
  simp [extendTerm, tailPart, hj]

lemma extend_energy (x : Exps s) (i j : ℕ) :
    weight (energy p) (extendTerm x i j) = weight (energy p) x := by
  simp [extendTerm, Finsupp.weight_single, energy]

lemma weight_x (m : Exps s) :
    weight (xWt p) m = weight (xWt p) (tailPart m) + (m (0, 0):ℝ) := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, xWt, wt]

lemma weight_pow (m : Exps s) (e : ℕ) :
    weight (powWt p e) m =
      weight (powWt p e) (tailPart m) + m (0, 0) + (m (1, 0):ℝ) * e := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, powWt, wt]

variable {D : ℕ} {L ε M K : ℝ}

lemma no_base {x : Exps s} (hx : x ∈ grid p s D L) (i : Fin 2) : x (i, 0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i, 0)

lemma recover {x : Exps s} (hx : x ∈ grid p s D L) (i j : ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0, 0) = i := by
  constructor
  · ext ⟨a, b⟩
    by_cases hb : b = 0
    · subst b; simp [tailPart, no_base hx]
    simp [tailPart, extendTerm, hb]
  · simp [extendTerm, no_base hx]

lemma tail_in_grid (hp : 0 < p) (hb : Budget p s D ε K L M) {m : Exps s}
    (hm : weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he : weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0, 0)) (m (1, 0)), reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [tailPart, hi']
  · rename_i hi
    suffices ((tailPart m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((tailPart m) i : ℝ) * energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb.cutoff))

/-! ### Lower bound on available inputs -/

lemma inputs (p s D : ℕ) [NeZero s] (L : ℝ) :
    ∃ U : Finset (Exps s),
      (∀ m ∈ U, Input p D L m) ∧
      (∑ x ∈ grid p s D L, ((D:ℝ) - weight (wt p) x)) ≤ U.card := by
  let d (x : Exps s) := weight (fun i : Slot s => p^i.2.val) x
  have hd (x) : (d x : ℝ) = weight (wt p) x := by
    simp [d, Finsupp.weight_apply, Finsupp.sum, wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q : (_ : Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x, i⟩, hxi, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, hi⟩ := mem_sigma.mp hxi
    have hi' : i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk, extendTerm, map_add, Finsupp.weight_single]
      rw [← hd]
      simp only [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one]
      exact_mod_cast (show d x + i + (D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq : q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0, 0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj : Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1, heq, (decode q' hq').1]
      · rw [← (decode q hq).2, heq, (decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add

/-! ### Cost of all violations -/

variable {e : ℕ} {m m' : Exps s}

lemma mark_sub (h : Violation p ε D L e m) (he : e ≠ 1) :
    m (0, 0) ≤ ⌊charge ε D e⌋₊ :=
  Nat.le_floor ((ite_eq_right he ▸ h.issue).2.le)

lemma mark_inj (h : Violation p ε D L e m) (h' : Violation p ε D L e m')
    (ht : tailPart m = tailPart m') (heq : mark ε D e m = mark ε D e m') :
    m = m' := by
  have h0 : m (0, 0) = m' (0, 0) := by
    by_cases he : e = 1
    · simpa [mark, he] using heq
    · simp [mark, he] at heq
      have := mark_sub h he
      have := mark_sub h' he
      omega
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m, weight_pow m', ht, h0] at hw
  have h1 : m (1, 0) = m' (1, 0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht, h0, h1]

lemma mark_bound (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    mark ε D e m + ε * D * e / 16 ≤ deviation p M (tailPart m) := by
  have hi := h.issue
  rw [weight_x] at hi
  split at hi
  · rename_i he
    subst e
    unfold target at hi
    simp only [mark, ite_true, if_true, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (neg_le_abs _)
    linear_combination hi.le + hb.slack + hb.big / 16
  · rename_i he
    have hbig : 100 ≤ ε * D * e :=
      hb.big.trans (le_mul_of_one_le_right (by linarith only [hb.big])
        (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold target at hx
    rw [mark, ite_eq_right he, Nat.cast_add, Nat.cast_one, Nat.cast_sub (mark_sub h he)]
    refine le_trans ?_ (le_abs_self _)
    unfold charge at hf ⊢
    linear_combination hf + hx + hb.half + 11 * hbig / 16

lemma mark_mem (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    (e, mark ε D e m) ∈ rectangle ε D (deviation p M (tailPart m)) := by
  have hm := mark_bound hb h
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h.pos, Nat.le_floor ((le_div_iff₀ hεD).mpr ?_)⟩,
    mem_Ioc.mpr ⟨Nat.succ_pos _, Nat.le_floor ?_⟩⟩
  · linarith only [hm, Nat.cast_nonneg (α:=ℝ) (mark ε D e m)]
  · exact (le_add_of_nonneg_right (by positivity)).trans hm

lemma rectangle_card (hεD : 0 < ε * D) {z : ℝ} (hz : 0 ≤ z) :
    ε * D * (rectangle ε D z).card ≤ 16 * z^2 := by
  rw [rectangle, card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero, Nat.cast_mul]
  have ha := (le_div_iff₀ hεD).mp (Nat.floor_le (by positivity : 0 ≤ 16 * z / (ε * D)))
  rw [← mul_assoc, mul_comm (ε * D), pow_two, ← mul_assoc 16]
  exact mul_le_mul ha (Nat.floor_le hz) (by positivity) (by positivity)

lemma violations (hp : 0 < p) (hb : Budget p s D ε K L M) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) ∧
      ε * D * B.card ≤ ∑ x ∈ grid p s D L, (16 * (deviation p M x)^2) := by
  let S := {q : ℕ × Exps s | Violation p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => rectangle ε D (deviation p M x)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × (ℕ × ℕ) :=
    ⟨tailPart q.2, q.1, mark ε D q.1 q.2⟩
  have henc : Set.MapsTo enc S codes := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le, mark_mem hb h⟩
  have hinj : Set.InjOn enc S := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m) ⟨e', m'⟩ (h' : Violation p ε D L e' m') heq
    simp only [enc, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨ht, rfl, hmark⟩ := heq
    rw [mark_inj h h' ht hmark]
  have hf : S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset, fun e m => by simp [S], ?_⟩
  have hc : hf.toFinset.card ≤ codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hεD.le) ?_
  unfold codes
  rw [card_sigma, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun _ _ => rectangle_card hεD (abs_nonneg _)

theorem packing (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Finset (ℕ × Exps s)),
      K * B.card < U.card ∧
      (∀ m ∈ U, Input p D L m) ∧
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) := by
  obtain ⟨L, M, h⟩ := exists_budget hp hs hε hε' hK hscale hD
  obtain ⟨U, hU, huc⟩ := inputs p s D L
  obtain ⟨B, hB, hbc⟩ := violations hp h
  refine ⟨L, U, B, ?_, hU, hB⟩
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) h.big
  have hk : 0 < K := zero_lt_one.trans_le hK
  apply lt_of_mul_lt_mul_left _ hεD.le
  simp only [deviation, sq_abs] at hbc
  have hg := h.gain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hg
  linear_combination K * hbc + (ε * D) * huc + hg

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Pull
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Evaluation and composition for two natural substitutions: pullback by a matrix and
substitution of a power for the first variable. -/

section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]

theorem waeval_pull [Algebra R A] (x : Fin 2 → W p s A) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]

theorem waeval_powX [Algebra R A] (x : Fin 2 → W p s A) (e : ℕ) (f : WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0 ^ e, x 1] f := by
  rw [powX, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Basic
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

/-! ## Disjoint addition -/

/-! ## Pure-slot formulas -/

/-- Pure-slot multiplication; equation (pure) of §2. -/
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h

omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)

namespace Starts

theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  ext j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)

open WittVector in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    ext ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]

theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩

theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

end Starts

section
variable [CharP R p]

theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)

theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)

end

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsSupport
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tools for weights and support

* Linearity, bounds and finite boxes for `Finsupp.weight` (we always
  use source `σ →₀ ℕ`).
* Rules for support predicates on multivariate polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

section

open Finsupp

variable {σ τ M : Type*}

section
variable [AddCommMonoid M]

theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]

end

end

open MvPolynomial
variable {σ R S K ι : Type*}

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  simp [keep, MvPolynomial, Finsupp.filterAddHom, Finsupp.filter_apply]
  split_ifs with h <;> simp [MvPolynomial.coeff, Finsupp.filter_apply, h]

@[simp] theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff, coeff_keep, and_comm]

theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2

theorem onSupp_sub_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by rw [coeff_sub, coeff_keep, ite_eq_left hm, sub_self])

theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg

theorem OnSupp.C_mul (hf : OnSupp P f) (r : R) : OnSupp P (C r * f) :=
  by rw [C_mul']; exact hf.smul r

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsBasic
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}

/-! ## Deg -/

theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg

/-! ## Low -/

theorem Low.sub {f g : MvPolynomial σ K} (hf : Low w d f) (hg : Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg

theorem Low.scaled (hf : Low w d f) {c : ℝ} (hc : 0 ≤ c) :
    Low (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm

theorem Low.mono (hf : Low w d f) (h : e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)

/-! ## High -/

theorem High.neg {f : MvPolynomial σ K} (hf : High w d f) : High w d (-f) :=
  OnSupp.neg hf

theorem High.sub {f g : MvPolynomial σ K} (hf : High w d f) (hg : High w d g) :
    High w d (f - g) := OnSupp.sub hf hg

theorem High.C_mul (hf : High w d f) (r : R) : High w d (C r * f) := OnSupp.C_mul hf r

theorem High.monomial {r : R} (h : d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h

theorem High.X {i : σ} (h : d < w i) : High w d (X i : MvPolynomial σ R) :=
  High.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)

/-! ## Homog -/

theorem Homog.sub {f g : MvPolynomial σ K} (hf : Homog w d f) (hg : Homog w d g) :
    Homog w d (f - g) := OnSupp.sub hf hg

theorem Homog.C_mul (hf : Homog w d f) (r : R) : Homog w d (_root_.MvPolynomial.C r * f) := OnSupp.C_mul hf r

theorem Homog.one (h : 0 = d) : Homog w d (1 : MvPolynomial σ R) := Homog.C h

theorem Homog.mul (hf : Homog w d f) (hg : Homog w e g) : Homog w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn

theorem Homog.scaled (hf : Homog w d f) (c : ℝ) :
    Homog (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]

theorem Homog.pow (hf : Homog w d f) (n : ℕ) : Homog w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

/-! ## Comparisons -/

theorem High.low (hf : High w d f) : Low w d f :=
  fun m hm => (hf m hm).le

theorem High.mul_low (hf : High w d f) (hg : Low w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn

theorem Low.mul_high (hf : Low w d f) (hg : High w e g) : High w (d + e) (f * g) := by
  rw [mul_comm, add_comm]
  exact hg.mul_low hf

theorem Low.mul_right (hf : Low w d f) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)

theorem Low.mul_left (hg : Low w d g) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw

theorem High.pow (hf : High w d f) {n : ℕ} (hn : 0 < n) : High w (n * d) (f ^ n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (hf.low.pow n).mul_high hf

/-! ## Ordinary total degrees -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsSubst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Real-weighted bounds under substitution

If each indeterminate of weight `w i` is sent to a polynomial of weighted
degree at most `w i`, then substitution preserves degree bounds. Likewise for
homogeneity and lower bounds. The increment formulations for Witt variables
will use this for substitutions of the individual slots.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}

section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}

-- First a flexible version allowing the images of coefficients to have
-- nonzero weight, with bounds depending on the corresponding monomial.

theorem Low.subst (hf : Low w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))

end

-- Convenient forms.

theorem Low.aeval [Algebra R S] (hf : Low w d f) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]

theorem Low.rename (hf : Low w d f) (hj : ∀ i, w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Ops
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt degree and the ring operations

`WDeg w d x` gives an upper degree bound `d` on a Witt vector `x` of
polynomials with respect to a weight `w`: slot `j` has degree at
most `d p^j`. This bound is preserved under addition; bounds add
under multiplication. Likewise we treat lower bounds `WLow` and
homogeneity `WHomog`, allowing signed weights and bounds.

In particular the ring law homogeneities used in §2 follow here.
Instead of the ghost recursion, we use a Rees algebra argument. Form
Laurent polynomials (even with real exponents) in `t` with coefficients
in our polynomial ring `A`. Take the Rees subring of sums where
the coefficient of `t^e` has degree at most `e`. Now `WDeg w d x` iff
`[t^d] * x` belongs to the Witt ring of this subring: indeed the slots of this
product are `t^(d p^j) x_j` by Teichmüller multiplication. The degree
bounds for addition and multiplication are immediate on this side.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

/-! ## Rees argument -/

section
open AddMonoidAlgebra

variable [Fact p.Prime]

/-- Upper degree bounds add under multiplication. -/
theorem WDeg.mul (hx : WDeg w d x) (hy : WDeg w e y) :
    WDeg w (d+e) (x * y) := by
  simp only [wdeg_iff_rees] at *
  have h : single (d+e) (1 : MvPolynomial τ R) = single d 1 * single e 1 := by
    rw [single_mul_single, one_mul]
  rw [map_mul, h, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy

end

/-! ## Degree, lower bound and homogeneity -/

theorem WLow.any (hw : ∀ i, 0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw

variable [Fact p.Prime]

theorem WLow.mul (hx : WLow w d x) (hy : WLow w e y) : WLow w (d+e) (x * y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy

theorem WHomog.mul (hx : WHomog w d x) (hy : WHomog w e y) : WHomog w (d+e) (x * y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)

/-! ## More operation bounds -/

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

private theorem prod_aux {M : Type*} [CommMonoid M] {f : ι → M} {c : ι → ℝ}
    {B : ℝ → M → Prop} (hmul : ∀ {x y d e}, B d x → B e y → B (d+e) (x * y))
    (hone : B 0 1) (h : ∀ i ∈ t, B (c i) (f i)) :
    B (∑ i ∈ t, c i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem WDeg.one : WDeg w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C

theorem WLow.sum (h : ∀ i ∈ t, WLow w d (z i)) : WLow w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h

theorem WLow.map_C {x : W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Low.C le_rfl

theorem WLow.one : WLow w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C

theorem WLow.prod {c : ι → ℝ} (h : ∀ i ∈ t, WLow w (c i) (z i)) :
    WLow w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WLow.mul WLow.one h

theorem WLow.pow (hx : WLow w d x) (n : ℕ) : WLow w (n * d) (x ^ n) := by
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

theorem WHomog.sum (h : ∀ i ∈ t, WHomog w d (z i)) : WHomog w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h

theorem WHomog.map_C {x : W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Homog.C rfl

theorem WHomog.one : WHomog w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C

theorem WHomog.prod {c : ι → ℝ} (h : ∀ i ∈ t, WHomog w (c i) (z i)) :
    WHomog w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WHomog.mul WHomog.one h

theorem WHomog.pow (hx : WHomog w d x) (n : ℕ) : WHomog w (n * d) (x ^ n) := by
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

omit [Fact p.Prime] in
theorem WLow.scaled (hx : WLow w d x) {c : ℝ} (hc : 0 ≤ c) :
    WLow (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Energy
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The energy bound

`WEnergy w x` says slot `j` of `x` has `w`-degree ≤ `j p^j`.
In characteristic `p` this condition is preserved by the ring operations,
notably by multiplication. As in §2, we use pure-slot multiplication.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

namespace WEnergy
variable [Fact p.Prime]

theorem trunc (hx : WEnergy w x) (j : Fin s) :
    WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem of_trunc (h : ∀ j : Fin s, WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)

theorem add (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x + y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)

omit [Fact p.Prime] in
theorem of_deg_zero (h : WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j

@[simp] theorem zero : WEnergy w (0 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero

theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C

theorem one : WEnergy w (1 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.one

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

theorem sum (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

omit [Fact p.Prime] in
theorem single {i : ℕ} {f : MvPolynomial τ R} (hf : Deg w (i * (p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero

variable [CharP R p]

/-- Energy is preserved under Witt multiplication. The cross term
from slots `i,j` contributes as a single slot `i+j` where the desired
bound splits as `i p^i p^j + j p^j p^i`. -/

theorem mul (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x * y) := by
  rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add, pow_add, add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    all_goals try with_reducible_and_instances rfl
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    all_goals try with_reducible_and_instances rfl
    rw [Nat.cast_pow]
    ring

theorem pow (hx : WEnergy w x) (n : ℕ) : WEnergy w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx

end WEnergy
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution bounds

Here we combine the `WDeg`, `WLow`, `WHomog` and `WEnergy` calculus
with substitution via `waeval`. In particular `Deg.shift` for
translation by a fixed tuple.

See also `ABC.Witt.Expand` for substitution by Witt ring polynomials.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}

/-! ## The weights -/

/-! ## Variable and substitution rules -/

section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}

protected theorem WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl

protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

protected theorem WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl

theorem Homog.waeval_wt (hf : Homog (wt p) d f)
    (hx : ∀ i, WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl

theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

end

/-! ## Translations -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_PullBounds
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Weight and energy bounds for coordinate changes. -/

section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  {f : WP (Fin 2) s R} {d : ℝ}

lemma slotwise_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (i : Fin 2) :
    WHomog (wt p) 1 ((c.map (W.map C)).mulVec wx i) := by
  rw [← zero_add (1 : ℝ)]
  exact WHomog.sum fun _ _ => WHomog.map_C.mul WHomog.wx

lemma homog_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Homog (wt p) d f) :
    Homog (wt p) d (pull c f) :=
  hf.waeval_wt (slotwise_pull c)

lemma energy_pull [CharP R p] (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (hf : Deg (energy p) d f) :
    Deg (energy p) d (pull c f) :=
  hf.waeval_energy fun _ => WEnergy.sum fun _ _ => WEnergy.map_C.mul WEnergy.wx

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Recipe
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number of vanishing conditions (lemma wit:count)

The theorem `recipe` selects a set of monomials to work in, along with a test set
of coefficient positions. For any linear coordinate substitution over the coefficient
ring, killing the coefficients at the test set suffices to meet both vanishing
objectives. Each test is a single linear equation over that ring.

This separates out the counting and filtration estimates from the linear algebra.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] {f : WP (Fin 2) s R} {ε D L : ℝ}

/-! ### Effect of the power substitution

Weight-D homogeneity goes to weight-(eD) homogeneity with respect to `powWt`.
Energy bounds are preserved. For the X-weight, lower bounds are multiplied by e.
-/

lemma homog_pow (hf : Homog (wt p) D f) (e : ℕ) :
    Homog (powWt p e) (e * D) (powX p e f) := by
  have h0 : WHomog (powWt p e) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Homog.X (by simp [powWt, wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Homog.X (by simp [powWt])

lemma low_pow (hf : Low (xWt p) D f) (e : ℕ) :
    Low (xWt p) (e * D) (powX p e f) := by
  have h0 : WLow (xWt p) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Low.X (by simp [xWt, wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt, wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Low.X (by simp [xWt])

variable [CharP R p]

lemma energy_pow (hf : Deg (energy p) D f) (e : ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e, WEnergy.wx⟩)

variable [NeZero s]

omit [Fact p.Prime] in
lemma xBase_eq (m : Exps s) :
    Finsupp.weight xBase m = (m (0, 0) : ℝ) := by
  have hw : (xBase : Slot s → ℝ) = Pi.single (0, 0) 1 := by
    ext i; simp [xBase, Pi.single_apply]
  rw [hw, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]

/-- Vanishing at all violations suffices. First the weight condition at e=1;
then use this to handle all higher powers. -/
lemma strong_of_vanish (hε : 0 < ε) (hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e m, Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he : 0 < e) (m) (hm : m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e * target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0, 0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he, homog_pow hd e m hm, energy_pow henergy e m hm, hbad⟩)
  have hx : Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx, fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [ite_eq_right he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm, hbad⟩

universe u

/-- Count of tests needed per coordinate system. The ratio tests/unknowns is < 1/K;
the very same list of monomials and tests works for every system, over any characteristic
p coefficient ring. -/
theorem recipe {K : ℝ} {T : ℕ}
    (hD : D = T * (p:ℝ)^(s-1)) (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hs : 2 ≤ s) (hT : s^6 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K) :
    ∃ (U : Finset (Fin 2 × Fin s →₀ ℕ)) (B : Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K * B.card < U.card ∧
      (∀ m ∈ U, Finsupp.weight (wt p) m = D) ∧
      ∀ {R : Type u} [CommRing R] [CharP R p] (f : WP (Fin 2) s R), f.support ⊆ U →
        ∀ c : Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B, (powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T * p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d, hD]
  rw [hDd]
  have hd : s^2 * p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 6)).trans hT)
  obtain ⟨L, U, B, hcount, hU, hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U, B, hcount, fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e, m) ((hB e m).mp hbad)

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Count_Main
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Auxiliary polynomial (first step in wit:target)

Apply the count `recipe` over a field, with several coordinate systems simultaneously.
The tests give a list of linear equations, fewer than the monomials we can use,
so a single nonzero polynomial can meet the stronger vanishing conditions for all
the systems.

## Guide to `ABC.Count`

We construct the initial auxiliary polynomial f₀ of §3. The task is simultaneous
vanishing for pairs of Witt variables, in several coordinate systems. For vanishing in
one system, write X and Y for the two Witt vectors *in that system*. In Lean we specify
each system by its matrix from (X,Y) back to original coordinates; `pull` is precomposition
with that matrix. We work entirely with formal polynomials. For the count, we don't even
need invertibility of the coordinate changes.

* `Statement`: `Strong` expresses the desired vanishing in a single system;
  `AuxBound` is the main existence statement in the form we need for abc, with a specific
  sufficient size hypothesis on s.
* `Tilt` and `Concentration`: find an energy cutoff, by a moments argument.
* `Encoding`: a packing argument bounding all violations of `Strong`.
* `Pull` and `PullBounds`: naturality, weight bounds.
* `Recipe`: result corresponding to `wit:count` (`recipe`).
* This file: obtains `auxBound` by linear algebra.

For the size hypothesis of `recipe`, K ≥ 1 stands for 1/ξ in `wit:count` (one only
needs ξ ≤ 1), and we use

  120 K ≤ (ε log s)^2.

For `AuxBound` take K equal to one plus the number of systems. The variance
estimate in `Concentration` gives the sufficient condition 4 + 8 K ≤ ε log s
used in `AuxBound` and `Vanishing.TargetLemma`. We retain exact homogeneity
for the exponent tests for coprime triples in the effective abc proof
(lines 919–1078 of the manuscript).

Though `AuxBound` for abc is stated over a field (not necessarily algebraically closed)
in universe 0, `recipe` allows systems over rings and is universe-polymorphic.

## Comparison with §3.1

As in the paper, the energy filtration is preserved by Witt substitutions, and we want
to impose some linear conditions (coefficient extractions upon certain substitutions)
at a cost that is low compared with the number of monomials to work with, below an energy
cutoff to be determined.

We make two simplifications within this setup:

1. Work with polynomials of *exact* homogeneous weight D. Then given the positive-slot
   part of a monomial there's a single parameter left for allocating both base exponents.
   (After substituting e-th powers for X, there's still homogeneity, with reweighting.)
   For each positive-part monomial of total weight w and deviation x of X-weight from
   its mean parameter M, we get
   * at least D − w choices of monomial for our ansatz,
   * at most 16 x²/(ε D) conditions per system (including all e together).

   Thus we only need a second moment estimate, not fourth.
2. Obtain the cutoff by averaging. Interpreting the above bounds as credits and charges,
   it's enough to be solvent in aggregate with a positive monotone discount factor
   depending on energy. We take this exponential, so the tilted exponents in different
   variables are independent geometric random variables. This lets us dispense with
   simplex integrals, using only a finite summation-by-parts calculation on a lattice box
   to bound the second moment. (We work truncated, with favorable boundary terms.)

As in the paper, the key to concentration is that we have harmonic divergence for the
center and summability of the squares for the variance. We set

  M ≈ (1/2 − ε/10) D,

the target used in the paper. For example, e=1 violations (X-weight < (1/2 − ε/4) D)
occur only if the positive-part X-weight is substantially *below* its center; for higher
powers, after the e=1 conditions, the full X-weight scales by e and we need to force most
excess into the base, so violations occur only if the positive-part X-weight (now in the
power-input variable) is substantially *above* its center.

## After f₀

The polynomial we've constructed need not be nonzero at any given target. But it meets
stronger-than-needed vanishing conditions so there's room for losses. A zero estimate and
a stability argument (the other parts of §3, formalized separately) will extract suitable
derivatives to give nonvanishing.
-/

section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Solve fewer linear equations than the allowed monomials. -/
theorem solve {σ ι K : Type*} [Field K] [Fintype ι] {U : Finset (σ →₀ ℕ)}
    (h : Fintype.card ι < U.card) (ℓ : ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f, f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i, ℓ i f = 0 := by
  let b : Module.Basis U K _ := basisRestrictSupport K (U : Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U : Set (σ →₀ ℕ)))
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f, fun he => hne (Subtype.ext he), f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩

theorem auxBound : AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq : 120 * (1 + (Fintype.card ι : ℝ)) ≤ (ε * Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U, B, hcard, hU, hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h : Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ : ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i, q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := solve h ℓ
  exact ⟨f, hf, fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i, ⟨q, hq⟩)⟩

end OAI.NumberTheory.ABC.Count
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A few convenient parameter bounds
-/

section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

lemma log_H : log P.H ≤ P.X := by
  rw [P.H_eq, log_pow]
  norm_num
  have hX : 10^10 ≤ P.X := (P.s_lo.trans P.s_le_k_q842).trans P.k_le_X_q842
  have h : log (P.X / 10000) ≤ P.X / 10000 := log_le_self (by positivity)
  rw [log_div P.X_pos_q842.ne' (by norm_num)] at h
  linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 10000)]

end OAI.NumberTheory.ABC.Effective.Params
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_EvenFibers
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps with equal-sized fibers

Utilities for repeating finite lists and changing their indexing. In particular, two
maps from one finite set to another, both having equal-sized fibers, agree after a
permutation.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Fintype

namespace EvenFibers

variable {ι κ τ : Type}

/-- A domain identified with a product, compatibility on the first coordinate. -/
theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm

theorem equiv (e : κ ≃ ι) : EvenFibers (e : κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl

theorem id : EvenFibers (id : ι → ι) := equiv (Equiv.refl _)

variable [Fintype ι] [Fintype κ] {f : κ → ι}

theorem card_mul (hf : EvenFibers f) (i : ι) :
    card ι * Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f), card_sigma]
  have h (a : ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem card_fiber (hf : EvenFibers f) (i : ι) :
    Nat.card {j // f j = i} = card κ / card ι := by
  have : Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)

/-- Assign coordinates in each fiber. -/
theorem exists_prod (hf : EvenFibers f) :
    ∃ e : κ ≃ ι × Fin (card κ / card ι), ∀ j, (e j).1 = f j := by
  classical
  let e (i : ι) : {j // f j = i} ≃ Fin (card κ / card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e), fun _ => rfl⟩

theorem dvd (hf : EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e, card_prod]
  exact dvd_mul_right _ _

/-- Align two maps by permuting the domain. -/
theorem exists_perm {g : κ → ι} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm κ, ∀ j, f j = g (e j) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm, fun j => ?_⟩
  rw [← he, ← hd, Equiv.trans_apply, Equiv.apply_symm_apply]

end EvenFibers

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_Shuttle
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport with flexible indexing

Final API for Section 7.1. A `Shuttle` between lists can carry us between any of
their expansions of suitable common length. Construct it from one concrete `Ride`
using `Shuttle.of_ride`. Compose shuttles via `Shuttle.trans`.

`Routing.Shuttle` extends the construction to other transport relations and
height budgets. Effective abc uses it to control folding modulo primes.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Decoder

section General

variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}

variable {R : Routing G H}

theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩

/-- Repeat a ride in parallel along an even-fiber map. -/
theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))

namespace Routing.Shuttle

variable {x : ι → G} {y : κ → G}

/-- One pair of equal-length expansions suffices. -/
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd_q842 hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp_q842 ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp_q842 ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d

/-- No expansion needed. -/
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : R.ride x w h ℓ) :
    Routing.Shuttle R x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t

theorem refl [Nonempty ι] (R : Routing G H) (x : ι → G) :
    Routing.Shuttle R x x 0 0 (Fintype.card ι) :=
  of_ride_self (R.refl x)

theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩

/-- Compose by multiplying length-divisibility parameters. -/
theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge_q842 hDE (dvd_mul_right _ _)).trans_same_q842 (u.enlarge_q842 hDE (dvd_mul_left _ _))

end Routing.Shuttle

end General

/-! ## Specialization to integer transport matrices -/

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_ExpansionScheduleProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Funding the path

At each scale `X`, with initial and final scales `L` and `Y`, set

```
σ = exp (-X / (16*s)) + exp (-L / (16*s)) * sqrt (X/Y).
```

This follows the manuscript's two terms. The first term prevents the
number of Hermite nodes from growing too quickly to keep the offsets
manageable. The second term keeps `X / σ`, which governs the height
charge, at most of order `Y sqrt (X/Y)` for fixed `L`, even if `Y` is enormous.
Both terms are summable on the geometric grid with exponentially small
(in `L`) sum, so also the leakage is exponentially small.

To absorb coarse factors, below `overhead s L` is exponential in `L`
but much smaller than the inverse initial strip error `1 / strip s L`.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Real (exp log sqrt)

lemma level_succ (s L : ℝ) (i : ℕ) :
    level s L (i+1) = (1 + 1 / (8*s)) * level s L i := by
  unfold level
  rw [pow_succ', mul_assoc]

namespace Large

variable {s R L : ℝ} (H : Large s R L)

include H

private lemma s_one : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans H.s_min
private lemma s_pos : 0 < s := zero_lt_one.trans_le H.s_one
private lemma R_one : 1 ≤ R := H.s_one.trans H.bound
private lemma R_pos : 0 < R := H.s_pos.trans_le H.bound

private lemma log_overhead_large :
    1000 * R^4 ≤ L / (128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h : 128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * R^4 * (128*s) = 128000 * R^4 * s := by ring
    _ ≤ R^3 * R^4 * R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial

private lemma base_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ L / (128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)

private lemma overhead_large :
    1000 * R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma overhead_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma overhead_one : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num : (1:ℝ) ≤ 1000).trans this

private lemma word_bound : exp (s^2) ≤ overhead s L := by
  rw [overhead, Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))

private lemma L_min : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num : (2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial

private lemma L_pos : 0 < L := zero_lt_two.trans_le H.L_min

private lemma strip_suppresses :
    strip s L * overhead s L ≤ 1 := by
  rw [strip, overhead, ← Real.exp_add, Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]

private lemma leak_budget :
    overhead s L ^ 3 * strip s L ≤ exp (-L / (64*s)) := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]

private lemma charge_budget :
    overhead s L ^ 3 / strip s L ≤ exp L := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos, H.s_one]

/- Pointwise constraints and one-step bills. We use overhead² at one
scale (one factor pays coarse algebraic constants, one pays word length),
reserving a third overhead factor to pay for summation. -/

private lemma sigma_small {a σ : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : σ ≤ 2 * strip s L) : σ ≤ a / (2 * s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd : 0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ * (2 * s^3) / a = σ * (2 * s^3) * (1 / a) := by ring
    _ ≤ 2 * strip s L * (2 * s^3) * (1 / a) := by gcongr
    _ ≤ 2 * strip s L * (2 * R^3) * R := by gcongr
    _ = strip s L * (4 * R^4) := by ring
    _ ≤ strip s L * (1000 * R^4) := by gcongr; norm_num
    _ ≤ strip s L * overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses

private lemma offsets {X σ : ℝ} (hX : L ≤ X) (hσ : strip s X ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd : 0 < strip s X := Real.exp_pos _
  calc
    12 * s^2 / σ^2 ≤ 1000 * s^2 / strip s X ^ 2 := by gcongr; norm_num
    _ ≤ overhead s L / strip s X ^ 2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one, H.L_pos.trans_le hX]

private lemma leakage {a X σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : strip s X ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < fee s a X σ := by unfold fee; positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * fee s a X σ + overhead s L * strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L * (3 * strip s X + 10 * s^3 * σ * (1 / a)) := by
        unfold fee
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]

private lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : strip s X ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp <;> ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr

private lemma funded {a X Y w : ℝ}
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s L ^ 2 * (Y / strip s L) * w)
      (overhead s L ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu : w ≤ 1 := by rw [hw, Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu : σ ≤ 2 * strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr

  refine ⟨?_, sp, H.sigma_small apos ha σu, ?_, H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov : 2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    -- The square-root term in σ pays enough even when X is huge.
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s L * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L * (overhead s L * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap

/- Summing over scales: strip errors decay by a factor of 2, and
the square-root terms grow geometrically with last term 1. -/

private lemma level_mono : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij

private lemma le_level (i : ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level, pow_zero, one_mul] using this

private lemma strip_step (i : ℕ) :
    2 * strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h : 128 * s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1 * strip s ((1 + 1 / (8*s)) * level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip, strip, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      linarith

private lemma sum_strip (j : ℕ) :
    (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s L := by
  let f (i : ℕ) := 2 * strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)

private lemma sqrt_step (Y : ℝ) (i : ℕ) :
    sqrt (level s L i / Y) ≤
      32*s * sqrt (level s L (i+1) / Y) - 32*s * sqrt (level s L i / Y) := by
  have hs := H.s_pos
  have a : 1 + 1 / (32*s) ≤ sqrt (1 + 1 / (8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b : 1 ≤ 32*s * sqrt (1 + 1 / (8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b

private lemma sum_sqrt (j : ℕ) :
    (∑ i ∈ Finset.range j, sqrt (level s L i / level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i : ℕ) := 32*s * sqrt (level s L i / level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne', Real.sqrt_one, mul_one]
      exact sub_le_self _ (by positivity)

private lemma schedule {a : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R) (j : ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ, fun i => overhead s L ^ 2 * (Y / strip s L) * w i,
    fun i => overhead s L ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L ^ 2 * (Y / strip s L) * overhead s L := by
        gcongr; linarith
      _ = Y * (overhead s L ^ 3 / strip s L) := by ring
      _ ≤ Y * exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s L * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)

end Large

/-- The budgets can be chosen with a lower bound on each interpolation parameter. -/
theorem scheduled_with_lower_bound {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs, hsR, hL⟩ apos ha j

end OAI.NumberTheory.ABC.Transport.Expansion
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_ExpansionPath
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the transport path (§7.4)

For one step of the geometric grid, a word of simple-root moves reaches
each mask in the larger box. We index simultaneously by smaller and larger
box masks `g` and `u`, with an extra index for Hermite samples.

To follow the word to `u`, always start from `g`. By choice of the word,
the distribution at any prefix is insensitive (up to small matching
loss) to appending a short simple-root move. Thus, at each letter we may
temporarily append the node offsets required by the Hermite ride.

Finally, match the endpoints (`g * u`) to the larger box itself,
insensitive to left multiplication by `g`.

Iteration uses the budgets from `Schedule`. The word argument applies
to any routing, including the folded transports in effective abc.
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Decoder Filter
open Real (exp log)

section Word

variable {C : Type} [AddCommMonoid C] [Preorder C]

private lemma batch_right {H : Type} [Group H] {R : Routing H C}
    {A B : Type} [Fintype A] [Fintype B]
    {x y : A × B → H} {h : C} {ℓ : ℝ}
    (hb : ∀ b, R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r : R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)

variable (boxes : BoxTheorems)
variable {s : ℕ} {R : Routing (G s ℤ) C}
variable {J : Type} [Fintype J]

variable {node : J → ℤ} {X : ℝ} {h : C} {ℓ : ℝ}

/-- Traverse one letter. Insert the node offsets via a match, apply
Hermite in blocks, and remove the offsets via another match. -/
private lemma letter
    (lines : Lines R node X h ℓ)
    (i : Fin s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X))
    (x y : Box s X → G s ℤ)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (node j)) (strip s X))
    (hy : ∀ j, Match y (fun g => y g * simple i (node j)) (strip s X)) :
    R.ride (fun gj : Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X + ℓ + strip s X) := by
  let withOffset (z : Box s X → G s ℤ) (gj : Box s X × J) :=
    z gj.1 * simple i (node gj.2)

  have into : R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along : R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g * simple i (node j)) (fun j => y g * simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out : R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add, add_zero] using R.trans (R.trans into along) out

include boxes

variable {Y : ℝ}

/-- Follow a word reaching one large-box mask `u`. -/
private lemma word (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    (u : Box s Y) :
    R.ride (fun gj : Box s X × J => gj.1.val)
      (fun gj => gj.1.val * u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X)) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul, zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))

/-- Batch over all large masks; remove the small mask by matching;
realize as shuttle for flexible lists. -/
lemma word_shuttle [Nonempty J] (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ) :
    Routing.Shuttle R (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X) + strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let start (ugj : Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj : Box s Y × Box s X × J) := ugj.2.1.val * ugj.1.val
  let stop (ugj : Box s Y × Box s X × J) := ugj.1.val
  have follow : R.ride start mid
      (wordLength s • h) (wordLength s * (strip s X + ℓ + strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd : R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp_q842 EvenFibers.fst_q842 EvenFibers.snd_q842) EvenFibers.fst_q842
  simpa only [add_zero] using! R.trans follow matchEnd

end Word

end OAI.NumberTheory.ABC.Transport.Expansion
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_BoxExpansion
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Expansion Real

variable (p : Params)

private lemma s_big : 1000 ≤ p.s := by
  have h : (1000 : ℝ) ≤ p.s := le_trans (by norm_num) p.s_lo
  exact_mod_cast h

private lemma X_big : 10 ≤ p.X :=
  (le_trans (by norm_num) p.s_lo).trans (p.s_le_k_q842.trans p.k_le_X_q842)

private lemma s_fourth : (p.s : ℝ) ^ 4 ≤ p.X :=
  (pow_le_pow_right₀ p.one_le_s (by decide : 4 ≤ 300)).trans (p.s_pow.trans p.k_le_X_q842)

private lemma exp_control {C : ℝ} (h : C ≤ (p.s : ℝ) ^ 300) : exp C ≤ p.X :=
  (exp_le_exp.mpr h).trans (p.k_lo.trans p.k_le_X_q842)

private lemma grid_mono {A : ℝ} (h : 1 ≤ A) : Monotone (level p.s A) :=
  fun _ _ he =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) he)
      (zero_le_one.trans h)

private lemma step_count {A : ℝ} (j : ℕ)
    (hA : 1 ≤ A) (hj : level p.s A j ≤ p.H) :
    (j : ℝ) ≤ p.X ^ 2 := by
  have hs2 : (p.s : ℝ) ^ 2 ≤ p.X :=
    (pow_le_pow_right₀ p.one_le_s (by decide)).trans (s_fourth p)
  have hden : 8 * (p.s : ℝ) + 1 ≤ p.X := by
    refine le_trans ?_ hs2
    nlinarith only [p.s_lo]
  have hr : 1 / p.X ≤ log (1 + 1 / (8 * p.s)) := calc
    _ ≤ 1 / (8 * (p.s : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hden
    _ = 1 - (1 + 1 / (8 * (p.s : ℝ)))⁻¹ := by
      have := p.s_pos
      field_simp
      ring
    _ ≤ _ := one_sub_inv_le_log_of_pos (by positivity)
  rw [sq, ← div_le_iff₀ p.X_pos_q842]
  calc
    _ ≤ log ((1 + 1 / (8 * (p.s : ℝ))) ^ j) := by
      rw [log_pow, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ log p.H := log_le_log (by positivity)
      ((le_mul_of_one_le_right (by positivity) hA).trans hj)
    _ ≤ _ := p.log_H

private lemma box_size {C : ℝ} (hc : (p.s : ℝ) ^ 4 ≤ C) (hC : C ≤ p.H) :
    log (Fintype.card (Box p.s C)) ≤ p.X * p.H := by
  have : 4 * (p.s : ℝ) ^ 3 ≤ p.X := by
    refine le_trans ?_ (s_fourth p)
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (by positivity)
  exact (boxTheorems_q842.log_card (s_big p) hc).trans
    (mul_le_mul this hC ((by positivity : (0 : ℝ) ≤ (p.s : ℝ) ^ 4).trans hc) p.X_pos_q842.le)

private lemma allowance {A d : ℝ} (hA : A ≤ (p.s : ℝ) ^ 300) (hd : 1 ≤ d) :
    1 / p.X ≤ exp (-A / d) := by
  have : A / d ≤ (p.s : ℝ) ^ 300 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hd)]
    exact hA.trans (le_mul_of_one_le_right (by positivity) hd)
  rw [neg_div, exp_neg, one_div]
  exact (inv_le_inv₀ p.X_pos_q842 (exp_pos _)).mpr (exp_control p this)

private lemma sigma_floor {A C B : ℝ}
    (hA : A ≤ (p.s : ℝ) ^ 300) (hc : 1 ≤ C) (hb : 0 < B) (hB : B ≤ p.H) :
    1 / p.X ^ 510 ≤ strip p.s A * √(C / B) := by
  have hs : 1 / p.X ≤ strip p.s A := allowance p hA (by linarith only [p.s_lo])
  have hX := p.one_le_X_q842
  have ht : 1 / p.X ^ 500 ≤ √(C / B) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, one_pow, ← pow_mul, show 500 * 2 = 1000 from rfl, ← p.H_eq]
    exact div_le_div₀ (zero_le_one.trans hc) hc hb hB
  calc
    _ ≤ 1 / p.X ^ 501 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hX (by decide))
    _ = (1 / p.X) * (1 / p.X ^ 500) := by rw [pow_succ' _ 500, one_div_mul_one_div]
    _ ≤ _ := mul_le_mul hs ht (by positivity) (exp_pos _).le

private lemma step_size {C C' : ℝ}
    (hc : (p.s : ℝ) ^ 4 ≤ C) (h : C ≤ C') (hC : C' ≤ p.H)
    {m ν : ℕ} (mp : 0 < m) (νp : 0 < ν)
    (hm : (m : ℝ) ≤ exp (C / 4)) (hν : (ν : ℝ) ≤ p.q) :
    log (Fintype.card (Box p.s C' × Box p.s C × Fin m × Fin ν)) ≤ p.X ^ 2 * p.H := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hn : log ν ≤ 4 * p.H := calc
    _ ≤ log (p.H ^ 4) := log_le_log (by positivity) (hν.trans p.q_hi)
    _ ≤ _ := by
      rw [log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (log_le_self p.H_pos_q842.le) (by norm_num)
  have hmin : 10 * p.H ≤ p.X * p.H :=
    mul_le_mul_of_nonneg_right (X_big p) p.H_pos_q842.le
  have hp := p.H_pos_q842.le
  calc
    _ ≤ p.X * p.H + (p.X * p.H + (C / 4 + 4 * p.H)) := by
      rw [log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      exact add_le_add (box_size p (hc.trans h) hC)
        (add_le_add (box_size p hc (h.trans hC))
          (add_le_add ((log_le_iff_le_exp (by positivity)).mpr hm) hn))
    _ ≤ 10 * (p.X * p.H) := by linarith only [hmin, h, hC, hp]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (X_big p) (mul_nonneg p.X_pos_q842.le hp)

variable {I : Type} {R : Routing (G p.s ℤ) (Option I → ℝ)}

/-- In a single expansion step the word has length at most `X`.
Folding adds at most `X * (q * X ^ 600)` in height cost
and `X * (1 / X ^ 40)` in leakage to the scheduled bounds. -/
private lemma step (can : CanMove p R) {C C' σ h ℓ : ℝ}
    (next : C' = (1 + 1 / (8 * (p.s : ℝ))) * C) (hle : C ≤ C') (hC : C' ≤ p.H)
    (budget : Funded p.s p.σ.a C σ h ℓ) (floor : 1 / p.X ^ 510 ≤ σ) :
    ∃ D : ℕ, log D ≤ p.X ^ 2 * p.H ∧
      Routing.Shuttle R (fun g : Box p.s C => g.val) (fun g : Box p.s C' => g.val)
        (labelCost (p.q * h) (p.X * (p.q * p.X ^ 600))) (ℓ + p.X * (1 / p.X ^ 40)) D := by
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := can σ floor budget.small
  have : NeZero m := ⟨mp.ne'⟩
  have : NeZero ν := ⟨νp.ne'⟩
  have hm := nodes.trans budget.offsets
  have lines : Lines R (fun j : Fin m × Fin ν => (j.1.val : ℤ)) C
      (labelCost (charge C m ν) (p.q * p.X ^ 600))
      (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a + 1 / p.X ^ 40) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact (Nat.cast_le.mpr j.1.isLt.le).trans hm
    · intro i g t ht
      have r := moves i g t
      simp only [simple_add_q842, ← mul_assoc] at r
      apply R.mono r _ le_rfl
      rintro (_ | i')
      · rw [labelCost_none, labelCost_none, charge]
        gcongr
      · exact le_rfl
  have length := boxTheorems_q842.wordLength_le (s_big p)
  have length' : (wordLength p.s : ℝ) ≤ p.X :=
    length.trans (exp_control p (pow_le_pow_right₀ p.one_le_s (by decide)))
  have hX := p.X_pos_q842
  have sh := word_shuttle boxTheorems_q842 (s_big p) budget.scale next lines
  refine ⟨_, ?_, sh.mono ?_ ?_⟩
  · exact step_size p budget.scale hle hC mp νp hm
      (samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny))
  · rintro (_ | i)
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_none, labelCost_none]
      exact budget.height (by positivity) length
        (by positivity) (by positivity) (by positivity) nodes samples
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_some, labelCost_some]
      exact mul_le_mul_of_nonneg_right length' (by positivity)
  · have clean := budget.leakage (by positivity) length
    unfold fee at clean
    linear_combination clean + (1 / p.X ^ 40) * length'

private lemma path (can : CanMove p R)
    {A : ℝ} (hA : (p.s : ℝ) ^ 4 ≤ A) (j : ℕ) (hj : level p.s A j ≤ p.H)
    {σ h ℓ : ℕ → ℝ}
    (budget : ∀ i < j, Funded p.s p.σ.a (level p.s A i) (σ i) (h i) (ℓ i))
    (floor : ∀ i < j, 1 / p.X ^ 510 ≤ σ i) :
    ∃ D : ℕ, log D ≤ (j + 1 : ℝ) * (p.X ^ 2 * p.H) ∧
      Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s (level p.s A j) => g.val)
        (labelCost (p.q * ∑ i ∈ Finset.range j, h i) (j * (p.X * (p.q * p.X ^ 600))))
        ((∑ i ∈ Finset.range j, ℓ i) + j * (p.X * (1 / p.X ^ 40))) D := by
  induction j with
  | zero =>
    rw [show level p.s A 0 = A from by simp [level]] at hj ⊢
    simp only [Nat.cast_zero, zero_add, zero_mul, one_mul,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [show labelCost (I := I) 0 0 = 0 by funext i; cases i <;> rfl]
    refine ⟨_, ?_, Routing.Shuttle.refl _ _⟩
    exact (box_size p hA hj).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ p.one_le_X_q842 (by decide)) p.H_pos_q842.le)
  | succ j ih =>
    have hle := grid_mono p ((one_le_pow₀ p.one_le_s).trans hA) (Nat.le_succ j)
    obtain ⟨D, size, sh⟩ := ih (hle.trans hj)
      (fun i hi => budget i (Nat.lt_succ_of_lt hi))
      (fun i hi => floor i (Nat.lt_succ_of_lt hi))
    obtain ⟨D', size', sh'⟩ := step p can (level_succ p.s A j) hle hj
      (budget j (Nat.lt_succ_self _)) (floor j (Nat.lt_succ_self _))
    rw [Nat.cast_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨_, ?_, (sh.trans sh').mono ?_ ?_⟩
    · rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr sh.pos.ne')
        (Nat.cast_ne_zero.mpr sh'.pos.ne'), add_mul, one_mul]
      exact add_le_add size size'
    · rintro (_ | i)
      · rw [Pi.add_apply, labelCost_none, labelCost_none, labelCost_none, mul_add]
      · rw [Pi.add_apply, labelCost_some, labelCost_some, labelCost_some, add_mul, one_mul]
    · rw [add_mul, one_mul, add_add_add_comm]

/-- Abstract expansion from elementary moves. -/
theorem expand (can : CanMove p R) : CanExpand p R := by
  intro A j B lo hi grid hj
  subst B
  rw [← p.H_eq] at hj
  have hs : 10 ^ 6 ≤ (p.s : ℝ) := le_trans (by norm_num) p.s_lo
  have ha : p.σ.a = 1 / (p.s : ℝ) ^ 7 := rfl
  obtain ⟨σ, h, ℓ, floor, budget, height, leak⟩ :=
    scheduled_with_lower_bound (L := A) hs (a := p.σ.a) (by rw [ha]; positivity)
      (le_self_pow₀ p.one_le_s (by decide : 7 ≠ 0)) (by rw [ha, one_div_one_div])
      (by rw [← pow_mul]; exact lo) j
  have low : (p.s : ℝ) ^ 4 ≤ A := (pow_le_pow_right₀ p.one_le_s (by decide)).trans lo
  have one : 1 ≤ A := (one_le_pow₀ p.one_le_s).trans low
  have high := hi.trans (pow_le_pow_right₀ p.one_le_s (by decide : 220 ≤ 300))
  have hlev (i : ℕ) : 1 ≤ level p.s A i := le_trans
    (by simpa [level] using one) (grid_mono p one (Nat.zero_le i))
  have count := step_count p j one hj
  obtain ⟨D, size, sh⟩ := path p can low j hj budget (fun i hi' =>
    (sigma_floor p high (hlev i) (zero_lt_one.trans_le (hlev j)) hj).trans (floor i hi'))
  have hX := p.one_le_X_q842
  refine ⟨D, size.trans ?_, sh.mono ?_ ?_⟩
  · have hcount : (j + 1 : ℝ) ≤ p.X ^ 3 := calc
      _ ≤ 2 * p.X ^ 2 := by linarith only [count, one_le_pow₀ (n := 2) hX]
      _ ≤ _ := by
        rw [pow_succ' _ 2]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (X_big p)) (sq_nonneg _)
    rw [p.H_eq]
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hX (by decide)
  · rintro (_ | i)
    · rw [labelCost_none, labelCost_none, mul_assoc]
      exact mul_le_mul_of_nonneg_left height (by positivity)
    · rw [labelCost_some, labelCost_some, mul_left_comm p.X (p.q : ℝ), mul_left_comm _ (p.q : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
      rw [← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ hX (by decide)
  · rw [two_mul]
    refine add_le_add leak (le_trans ?_ (allowance p high (by linarith only [p.s_lo])))
    refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
    rw [← mul_assoc, mul_one_div, ← pow_succ, div_le_div_iff₀ (by positivity) p.X_pos_q842,
      one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hX (by decide)

end OAI.NumberTheory.ABC.Effective.Fold
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_BoxScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC.Transport

private theorem ec42542_1180_1_30 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1180_1_12 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1180_1_12 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1180_1_12 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1180_1_12 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1180_1_12 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec42542_1180_1_12 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1180_1_12 p) → @LE.le Real Real.instLE (ec42542_1180_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1180_1_12 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.true (ec42542_1180_1_12 p)

private theorem ec42542_1180_1_45 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1180_1_12 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1180_1_12 p) ec42542_1180_1_13)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1180_1_12 p) ec42542_1180_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec42542_1180_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec42542_1180_1_12 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1180_1_12 p) → @LE.le Real Real.instLE (ec42542_1180_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1180_1_12 p) ec42542_1180_1_13) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1180_1_30 p ec42542_1180_1_13 ((by decide +kernel))).2

private theorem ec42542_1180_1_69 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec42542_1180_1_48 ec42542_1180_1_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec42542_1180_1_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec42542_1180_1_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec42542_1180_1_48 ec42542_1180_1_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec42542_1180_1_98 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec42542_1180_1_51 (ec42542_1180_1_57 p)) (ec42542_1180_1_57 p) Bool.false (nat_lit 512) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec42542_1180_1_51 (ec42542_1180_1_57 p) Bool.false (nat_lit 512) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 512))

private theorem ec42542_1180_1_108 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105

private theorem ec42542_1180_1_109 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1180_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105

private theorem ec42542_1180_1_110 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105 ec42542_1180_1_11 ec42542_1180_1_105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105

private theorem ec42542_1180_1_132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p) ec42542_1180_1_15 (ec42542_1180_1_123 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p)

private theorem ec42542_1180_1_133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1180_1_15 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p)

private theorem ec42542_1180_1_134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_15 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p)

private theorem ec42542_1180_1_148 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105 ec42542_1180_1_2 ec42542_1180_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105 ec42542_1180_1_2 ec42542_1180_1_82 ec42542_1180_1_39 ec42542_1180_1_110

private theorem ec42542_1180_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p) ec42542_1180_1_1 (ec42542_1180_1_106 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p) ec42542_1180_1_1 (ec42542_1180_1_57 p) (ec42542_1180_1_106 p) (ec42542_1180_1_132 p)

private theorem ec42542_1180_1_161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)

private theorem ec42542_1180_1_162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_61 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)

private theorem ec42542_1180_1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1180_1_61 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)

private theorem ec42542_1180_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_61 (ec42542_1180_1_159 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)

private theorem ec42542_1180_1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec42542_1180_1_163 p)

private theorem ec42542_1180_1_176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_58 (ec42542_1180_1_158 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_58 ec42542_1180_1_10 (ec42542_1180_1_158 p) (ec42542_1180_1_165 p)

private theorem ec42542_1180_1_177 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1180_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105 (Nat.add ec42542_1180_1_42 ec42542_1180_1_49) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1180_1_82 (nat_lit 0) (ec42542_1180_1_21 ec42542_1180_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec42542_1180_1_107) (ec42542_1180_1_109 ec42542_1180_1_2 ec42542_1180_1_82 ec42542_1180_1_39 ec42542_1180_1_110) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec42542_1180_1_107 ec42542_1180_1_42 ec42542_1180_1_49 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec42542_1180_1_107 ec42542_1180_1_37 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec42542_1180_1_107 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1180_1_22 (nat_lit 0) ec42542_1180_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec42542_1180_1_107) (ec42542_1180_1_108 (nat_lit 1) ec42542_1180_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec42542_1180_1_148) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec42542_1180_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec42542_1180_1_22) ec42542_1180_1_82 ec42542_1180_1_34 ec42542_1180_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec42542_1180_1_107 ec42542_1180_1_22 ec42542_1180_1_26 (nat_lit 10000000000) (ec42542_1180_1_109 (nat_lit 1) ec42542_1180_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec42542_1180_1_148)) (ec42542_1180_1_108 ec42542_1180_1_2 ec42542_1180_1_82 ec42542_1180_1_39 ec42542_1180_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec42542_1180_1_82 ec42542_1180_1_22 Bool.false (nat_lit 10000000000) (nat_lit 0) ec42542_1180_1_69)))

private theorem ec42542_1180_1_178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_54 (ec42542_1180_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_54 ec42542_1180_1_6 (ec42542_1180_1_157 p) (ec42542_1180_1_176 p)

private theorem ec42542_1180_1_179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_52 (ec42542_1180_1_153 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_52 (ec42542_1180_1_104 p) (ec42542_1180_1_153 p) (ec42542_1180_1_178 p)

private theorem ec42542_1180_1_180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_47 (ec42542_1180_1_149 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_47 ec42542_1180_1_86 (ec42542_1180_1_149 p) (ec42542_1180_1_179 p)

private theorem ec42542_1180_1_181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_44 (ec42542_1180_1_143 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_44 (ec42542_1180_1_60 p) (ec42542_1180_1_143 p) (ec42542_1180_1_180 p)

private theorem ec42542_1180_1_182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)) (ec42542_1180_1_27 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_61 ec42542_1180_1_43) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_162 p ec42542_1180_1_43 (ec42542_1180_1_27 p) (ec42542_1180_1_142 p) (ec42542_1180_1_181 p)

private theorem ec42542_1180_1_183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_43 (ec42542_1180_1_142 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_43 (ec42542_1180_1_27 p) (ec42542_1180_1_142 p) (ec42542_1180_1_181 p)

private theorem ec42542_1180_1_184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_40 ec42542_1180_1_120 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_40 (ec42542_1180_1_59 p) ec42542_1180_1_120 (ec42542_1180_1_183 p)

private theorem ec42542_1180_1_185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1180_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1180_1_61 ec42542_1180_1_33) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_164 p ec42542_1180_1_33 ec42542_1180_1_55 ec42542_1180_1_95 (ec42542_1180_1_184 p)

private theorem ec42542_1180_1_186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_33 ec42542_1180_1_95 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_33 ec42542_1180_1_55 ec42542_1180_1_95 (ec42542_1180_1_184 p)

private theorem ec42542_1180_1_187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_29 ec42542_1180_1_72 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_29 ec42542_1180_1_9 ec42542_1180_1_72 (ec42542_1180_1_186 p)

private theorem ec42542_1180_1_188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_17 ec42542_1180_1_53 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_17 ec42542_1180_1_8 ec42542_1180_1_53 (ec42542_1180_1_187 p)

private theorem ec42542_1180_1_189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) ec42542_1180_1_5 ec42542_1180_1_35 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_161 p ec42542_1180_1_5 ec42542_1180_1_22 ec42542_1180_1_35 (ec42542_1180_1_188 p)

private theorem ec42542_1180_1_190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)) ec42542_1180_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_61 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_162 p (nat_lit 1) ec42542_1180_1_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 463184)) (ec42542_1180_1_189 p)

private theorem ec42542_1180_1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ (nat_lit 1151)) ec42542_1180_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_172 p ec42542_1180_1_128 Bool.false (nat_lit 1151) (ec42542_1180_1_168 p ec42542_1180_1_86 (ec42542_1180_1_27 p) ec42542_1180_1_94 ec42542_1180_1_87 (ec42542_1180_1_164 p ec42542_1180_1_47 ec42542_1180_1_86 (ec42542_1180_1_149 p) (ec42542_1180_1_179 p)) (ec42542_1180_1_182 p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true ec42542_1180_1_82 (ec42542_1180_1_12 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec42542_1180_1_177))

private theorem ec42542_1180_1_192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ (nat_lit 63)) ec42542_1180_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_172 p ec42542_1180_1_121 Bool.false (nat_lit 63) (ec42542_1180_1_170 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1180_1_27 p)) (ec42542_1180_1_59 p) ec42542_1180_1_89 ec42542_1180_1_83 (ec42542_1180_1_171 p (ec42542_1180_1_27 p) ec42542_1180_1_88 (nat_lit 214) (ec42542_1180_1_164 p ec42542_1180_1_43 (ec42542_1180_1_27 p) (ec42542_1180_1_142 p) (ec42542_1180_1_181 p))) (ec42542_1180_1_162 p ec42542_1180_1_40 (ec42542_1180_1_59 p) ec42542_1180_1_120 (ec42542_1180_1_183 p)) (ec42542_1180_1_45 p).2.1)

private theorem ec42542_1180_1_193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) ec42542_1180_1_145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_129 ec42542_1180_1_145) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_129 ec42542_1180_1_145 Bool.false Bool.false (ec42542_1180_1_191 p)

private theorem ec42542_1180_1_194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) ec42542_1180_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_124 ec42542_1180_1_150) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_124 ec42542_1180_1_150 Bool.false Bool.false (ec42542_1180_1_192 p)

private theorem ec42542_1180_1_195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec42542_1180_1_55 ec42542_1180_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_68 ec42542_1180_1_81) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_170 p ec42542_1180_1_22 ec42542_1180_1_55 ec42542_1180_1_68 ec42542_1180_1_81 (ec42542_1180_1_164 p ec42542_1180_1_5 ec42542_1180_1_22 ec42542_1180_1_35 (ec42542_1180_1_188 p)) (ec42542_1180_1_162 p ec42542_1180_1_33 ec42542_1180_1_55 ec42542_1180_1_95 (ec42542_1180_1_184 p))

private theorem ec42542_1180_1_196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_68 ec42542_1180_1_81) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec42542_1180_1_55 ec42542_1180_1_22 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842)

private theorem ec42542_1180_1_197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1180_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1180_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_85 ec42542_1180_1_78) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_168 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1180_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1180_1_9) ec42542_1180_1_85 ec42542_1180_1_78 (ec42542_1180_1_171 p ec42542_1180_1_55 ec42542_1180_1_80 (nat_lit 594) (ec42542_1180_1_185 p)) (ec42542_1180_1_173 p ec42542_1180_1_9 ec42542_1180_1_76 (nat_lit 256) (ec42542_1180_1_162 p ec42542_1180_1_29 ec42542_1180_1_9 ec42542_1180_1_72 (ec42542_1180_1_186 p)))

private theorem ec42542_1180_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_85 ec42542_1180_1_78) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_197 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec42542_1180_1_199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec42542_1180_1_7 ec42542_1180_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_80 ec42542_1180_1_65) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_170 p ec42542_1180_1_55 ec42542_1180_1_7 ec42542_1180_1_80 ec42542_1180_1_65 (ec42542_1180_1_185 p) (ec42542_1180_1_190 p)

private theorem ec42542_1180_1_200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_80 ec42542_1180_1_65) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_199 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true)

private theorem ec42542_1180_1_201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec42542_1180_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1180_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_79 ec42542_1180_1_71) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_170 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1180_1_9) ec42542_1180_1_8 ec42542_1180_1_79 ec42542_1180_1_71 (ec42542_1180_1_171 p ec42542_1180_1_9 ec42542_1180_1_75 (nat_lit 10) (ec42542_1180_1_164 p ec42542_1180_1_29 ec42542_1180_1_9 ec42542_1180_1_72 (ec42542_1180_1_186 p))) (ec42542_1180_1_162 p ec42542_1180_1_17 ec42542_1180_1_8 ec42542_1180_1_53 (ec42542_1180_1_187 p))

private theorem ec42542_1180_1_202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_79 ec42542_1180_1_71) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_201 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec42542_1180_1_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ (nat_lit 37673)) ec42542_1180_1_113) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_172 p ec42542_1180_1_113 Bool.false (nat_lit 37673) (ec42542_1180_1_196 p)

private theorem ec42542_1180_1_204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ (nat_lit 44)) ec42542_1180_1_118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_172 p ec42542_1180_1_118 Bool.false (nat_lit 44) (ec42542_1180_1_198 p)

private theorem ec42542_1180_1_205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ (nat_lit 10943)) ec42542_1180_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_172 p ec42542_1180_1_112 Bool.false (nat_lit 10943) (ec42542_1180_1_200 p)

private theorem ec42542_1180_1_206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ (nat_lit 1151)) ec42542_1180_1_115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_172 p ec42542_1180_1_115 Bool.false (nat_lit 1151) (ec42542_1180_1_202 p)

private theorem ec42542_1180_1_207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) ec42542_1180_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_117 ec42542_1180_1_119) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_117 ec42542_1180_1_119 Bool.false Bool.false (ec42542_1180_1_206 p)

private theorem ec42542_1180_1_208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1180_1_19 ec42542_1180_1_8)) (Nat.add ec42542_1180_1_66 ec42542_1180_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec42542_1180_1_163 p) ec42542_1180_1_19 ec42542_1180_1_8 ec42542_1180_1_66 ec42542_1180_1_74 (ec42542_1180_1_171 p ec42542_1180_1_7 ec42542_1180_1_64 (nat_lit 10) (ec42542_1180_1_164 p (nat_lit 1) ec42542_1180_1_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 463184)) (ec42542_1180_1_189 p))) (ec42542_1180_1_164 p ec42542_1180_1_17 ec42542_1180_1_8 ec42542_1180_1_53 (ec42542_1180_1_187 p))

private theorem ec42542_1180_1_209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1180_1_163 p) ec42542_1180_1_6 ec42542_1180_1_100 → @Eq Real ec42542_1180_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1180_1_19 ec42542_1180_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_111 ec42542_1180_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_170 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1180_1_19 ec42542_1180_1_8) ec42542_1180_1_6 ec42542_1180_1_111 ec42542_1180_1_100 (ec42542_1180_1_208 p)

private theorem ec42542_1180_1_210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_130 ec42542_1180_1_138) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_130 ec42542_1180_1_138 Bool.false Bool.false (ec42542_1180_1_172 p ec42542_1180_1_126 Bool.false (nat_lit 63) (ec42542_1180_1_167 p (ec42542_1180_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec42542_1180_1_27 p)) ec42542_1180_1_90 ec42542_1180_1_91 (ec42542_1180_1_164 p ec42542_1180_1_44 (ec42542_1180_1_60 p) (ec42542_1180_1_143 p) (ec42542_1180_1_180 p)) (ec42542_1180_1_173 p (ec42542_1180_1_27 p) ec42542_1180_1_87 (nat_lit 196) (ec42542_1180_1_182 p)) (ec42542_1180_1_30 p ec42542_1180_1_14 ((by decide +kernel))).2.2.1)) (ec42542_1180_1_172 p ec42542_1180_1_137 Bool.false (nat_lit 1151) (ec42542_1180_1_170 p ec42542_1180_1_6 ec42542_1180_1_86 ec42542_1180_1_99 ec42542_1180_1_93 (ec42542_1180_1_164 p ec42542_1180_1_54 ec42542_1180_1_6 (ec42542_1180_1_157 p) (ec42542_1180_1_176 p)) (ec42542_1180_1_162 p ec42542_1180_1_47 ec42542_1180_1_86 (ec42542_1180_1_149 p) (ec42542_1180_1_179 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.true ec42542_1180_1_82 Bool.false (nat_lit 10000000000) (nat_lit 1) ec42542_1180_1_69)))

private theorem ec42542_1180_1_211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec42542_1180_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1180_1_19 ec42542_1180_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_111 ec42542_1180_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_209 p (ec42542_1180_1_162 p ec42542_1180_1_54 ec42542_1180_1_6 (ec42542_1180_1_157 p) (ec42542_1180_1_176 p))

private theorem ec42542_1180_1_212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_111 ec42542_1180_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_211 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec42542_1180_1_213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.mul (Nat.succ (nat_lit 1151)) ec42542_1180_1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_172 p ec42542_1180_1_140 Bool.false (nat_lit 1151) (ec42542_1180_1_212 p)

private theorem ec42542_1180_1_214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) ec42542_1180_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_141 ec42542_1180_1_147) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_141 ec42542_1180_1_147 Bool.false Bool.false (ec42542_1180_1_213 p)

private theorem ec42542_1180_1_215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_77 ec42542_1180_1_116) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_77 ec42542_1180_1_116 Bool.true Bool.false (ec42542_1180_1_172 p ec42542_1180_1_73 Bool.true (nat_lit 37673) (ec42542_1180_1_169 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1180_1_22 (nat_lit 0) ec42542_1180_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec42542_1180_1_163 p)) (ec42542_1180_1_162 p ec42542_1180_1_5 ec42542_1180_1_22 ec42542_1180_1_35 (ec42542_1180_1_188 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec42542_1180_1_203 p)

private theorem ec42542_1180_1_216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_125 ec42542_1180_1_114) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_125 ec42542_1180_1_114 Bool.false Bool.false (ec42542_1180_1_172 p ec42542_1180_1_122 Bool.false (nat_lit 63) (ec42542_1180_1_167 p ec42542_1180_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec42542_1180_1_7) ec42542_1180_1_102 ec42542_1180_1_70 (ec42542_1180_1_164 p ec42542_1180_1_58 ec42542_1180_1_10 (ec42542_1180_1_158 p) (ec42542_1180_1_165 p)) (ec42542_1180_1_173 p ec42542_1180_1_7 ec42542_1180_1_65 (nat_lit 9) (ec42542_1180_1_190 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.true (nat_lit 512) (nat_lit 9) (nat_lit 2) ((by decide +kernel))))) (ec42542_1180_1_205 p)

private theorem ec42542_1180_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_117 ec42542_1180_1_119) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_207 p (ec42542_1180_1_204 p)

private theorem ec42542_1180_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) ec42542_1180_1_152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_146 ec42542_1180_1_152) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_146 ec42542_1180_1_152 Bool.false Bool.false (ec42542_1180_1_217 p)

private theorem ec42542_1180_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_124 ec42542_1180_1_150) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_194 p (ec42542_1180_1_210 p)

private theorem ec42542_1180_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_141 ec42542_1180_1_147) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_214 p (ec42542_1180_1_216 p)

private theorem ec42542_1180_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) ec42542_1180_1_160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1180_1_163 p) (Nat.add ec42542_1180_1_155 ec42542_1180_1_160) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_166 p ec42542_1180_1_155 ec42542_1180_1_160 Bool.false Bool.false (ec42542_1180_1_220 p)

private theorem ec42542_1180_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec42542_1180_1_101 p) (ec42542_1180_1_56 p)) → @LT.lt Real Real.instLT (ec42542_1180_1_56 p) (ec42542_1180_1_101 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec42542_1180_1_101 p) (ec42542_1180_1_56 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec42542_1180_1_101 p) (ec42542_1180_1_56 p) h

private theorem ec42542_1180_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec42542_1180_1_101 p) (ec42542_1180_1_56 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec42542_1180_1_101 p) (ec42542_1180_1_56 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p) (Nat.add ec42542_1180_1_174 ec42542_1180_1_175) (ec42542_1180_1_166 p ec42542_1180_1_174 ec42542_1180_1_175 Bool.true Bool.false (ec42542_1180_1_166 p ec42542_1180_1_151 ec42542_1180_1_156 Bool.true Bool.false (ec42542_1180_1_166 p ec42542_1180_1_131 ec42542_1180_1_139 Bool.true Bool.true (ec42542_1180_1_172 p ec42542_1180_1_127 Bool.true (nat_lit 63) (ec42542_1180_1_169 p (ec42542_1180_1_59 p) (ec42542_1180_1_104 p) ec42542_1180_1_84 ec42542_1180_1_96 (ec42542_1180_1_164 p ec42542_1180_1_40 (ec42542_1180_1_59 p) ec42542_1180_1_120 (ec42542_1180_1_183 p)) (ec42542_1180_1_162 p ec42542_1180_1_52 (ec42542_1180_1_104 p) (ec42542_1180_1_153 p) (ec42542_1180_1_178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.true (ec42542_1180_1_56 p) (ec42542_1180_1_101 p) (ec42542_1180_1_222 p h) ((ec42542_1180_1_45 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1180_1_82 (ec42542_1180_1_12 p) ec42542_1180_1_177 (OAI.NumberTheory.ABC.Effective.Params.s_lo p)))))) (ec42542_1180_1_215 p)) (ec42542_1180_1_219 p)) (ec42542_1180_1_221 p (ec42542_1180_1_218 p (ec42542_1180_1_193 p (ec42542_1180_1_172 p ec42542_1180_1_144 Bool.false (nat_lit 63) (ec42542_1180_1_167 p (ec42542_1180_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1180_1_60 p) ec42542_1180_1_10) ec42542_1180_1_97 ec42542_1180_1_136 (ec42542_1180_1_164 p ec42542_1180_1_52 (ec42542_1180_1_104 p) (ec42542_1180_1_153 p) (ec42542_1180_1_178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec42542_1180_1_163 p) (ec42542_1180_1_60 p) ec42542_1180_1_10 ec42542_1180_1_92 ec42542_1180_1_103 (ec42542_1180_1_162 p ec42542_1180_1_44 (ec42542_1180_1_60 p) (ec42542_1180_1_143 p) (ec42542_1180_1_180 p)) (ec42542_1180_1_162 p ec42542_1180_1_58 ec42542_1180_1_10 (ec42542_1180_1_158 p) (ec42542_1180_1_165 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.true (ec42542_1180_1_101 p) (ec42542_1180_1_57 p) Bool.false (nat_lit 512) (nat_lit 1) (ec42542_1180_1_98 p) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p) (Nat.add ec42542_1180_1_31 ec42542_1180_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1180_1_57 p) (nat_lit 0) (ec42542_1180_1_18 ec42542_1180_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec42542_1180_1_135 p)) (ec42542_1180_1_133 p ec42542_1180_1_1 (ec42542_1180_1_57 p) (ec42542_1180_1_106 p) (ec42542_1180_1_132 p)) (nat_lit 511) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec42542_1180_1_135 p) ec42542_1180_1_31 ec42542_1180_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec42542_1180_1_135 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1180_1_101 p) (nat_lit 0) ec42542_1180_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec42542_1180_1_135 p)) (ec42542_1180_1_134 p (nat_lit 1) (ec42542_1180_1_101 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec42542_1180_1_154 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1180_1_56 p) (ec42542_1180_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec42542_1180_1_12 p) ec42542_1180_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 107))).1 (ec42542_1180_1_222 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec42542_1180_1_135 p) (ec42542_1180_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec42542_1180_1_57 p)) ec42542_1180_1_25 ec42542_1180_1_38 (ec42542_1180_1_133 p (nat_lit 1) (ec42542_1180_1_101 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec42542_1180_1_154 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec42542_1180_1_135 p) (ec42542_1180_1_57 p) ec42542_1180_1_36 (nat_lit 512) (ec42542_1180_1_134 p ec42542_1180_1_1 (ec42542_1180_1_57 p) (ec42542_1180_1_106 p) (ec42542_1180_1_132 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec42542_1180_1_101 p) (ec42542_1180_1_57 p) Bool.false (nat_lit 512) (nat_lit 0) (ec42542_1180_1_98 p)))))))))))) ((by decide +kernel))

private theorem ec42542_1362_1_4 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec42542_1362_1_8 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec42542_1362_1_11 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_8 p).1

private theorem ec42542_1362_1_17 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_8 p).2.1

private theorem ec42542_1362_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_20 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p))) (And (@LT.lt Real Real.instLT (ec42542_1362_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p))) (@LE.le Real Real.instLE (ec42542_1362_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec42542_1362_1_20 p)

private theorem ec42542_1362_1_40 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_26 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1362_1_26 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1362_1_26 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1362_1_26 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_26 p) → @LE.le Real Real.instLE (ec42542_1362_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1362_1_26 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec42542_1362_1_26 p)

private theorem ec42542_1362_1_47 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p))) (And (@LT.lt Real Real.instLT (ec42542_1362_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p))) (@LE.le Real Real.instLE (ec42542_1362_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec42542_1362_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_39 p).2

private theorem ec42542_1362_1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1362_1_27)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1362_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec42542_1362_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1362_1_27) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1362_1_27 ((by decide +kernel))).2

private theorem ec42542_1362_1_68 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1362_1_26 p) ec42542_1362_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1362_1_26 p) ec42542_1362_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec42542_1362_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_26 p) → @LE.le Real Real.instLE (ec42542_1362_1_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1362_1_26 p) ec42542_1362_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_40 p ec42542_1362_1_21 ((by decide +kernel))).2

private theorem ec42542_1362_1_84 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec42542_1362_1_80 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec42542_1362_1_80 p))) (ec42542_1362_1_80 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec42542_1362_1_80 p)

private theorem ec42542_1362_1_87 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec42542_1362_1_82 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec42542_1362_1_82 p))) (ec42542_1362_1_82 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec42542_1362_1_82 p)

private theorem ec42542_1362_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec42542_1362_1_80 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_84 p).1

private theorem ec42542_1362_1_89 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec42542_1362_1_82 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_87 p).1

private theorem ec42542_1362_1_96 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec42542_1362_1_75 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec42542_1362_1_75 p) (ec42542_1362_1_17 p)

private theorem ec42542_1362_1_98 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec42542_1362_1_71 (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec42542_1362_1_71 (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec42542_1362_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec42542_1362_1_71 ec42542_1362_1_24) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec42542_1362_1_24) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec42542_1362_1_24) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec42542_1362_1_71 ec42542_1362_1_24 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec42542_1362_1_111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LT.lt Real Real.instLT (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LE.le Real Real.instLE (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LE.le Real Real.instLE (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LE.le Real Real.instLE (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_48 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_48 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)

private theorem ec42542_1362_1_115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LE.le Real Real.instLE (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_99 p) → @LE.le Real Real.instLE (ec42542_1362_1_99 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1362_1_48 p) → @LE.le Real Real.instLE (ec42542_1362_1_48 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_48 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_48 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_111 p).2.2.2.2

private theorem ec42542_1362_1_122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_22 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)

private theorem ec42542_1362_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p) ec42542_1362_1_22 (ec42542_1362_1_114 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)

private theorem ec42542_1362_1_125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_22 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)

private theorem ec42542_1362_1_127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec42542_1362_1_126 p)

private theorem ec42542_1362_1_129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_126 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec42542_1362_1_126 p)

private theorem ec42542_1362_1_148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_126 p) ec42542_1362_1_58 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_126 p) (Nat.mul (Nat.succ n) ec42542_1362_1_58) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec42542_1362_1_126 p) ec42542_1362_1_58

private theorem ec42542_1362_1_149 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135

private theorem ec42542_1362_1_150 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135

private theorem ec42542_1362_1_152 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135 ec42542_1362_1_28 ec42542_1362_1_135 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135

private theorem ec42542_1362_1_177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_126 p) ec42542_1362_1_66 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_126 p) ec42542_1362_1_74 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_126 p) (Nat.add ec42542_1362_1_66 ec42542_1362_1_74) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec42542_1362_1_126 p) ec42542_1362_1_66 ec42542_1362_1_74

private theorem ec42542_1362_1_212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1362_1_75 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec42542_1362_1_64 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1362_1_83 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec42542_1362_1_89 p) (ec42542_1362_1_11 p))) (ec42542_1362_1_96 p)

private theorem ec42542_1362_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_22 ec42542_1362_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_122 p ec42542_1362_1_0 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec42542_1362_1_105 p) (ec42542_1362_1_124 p)

private theorem ec42542_1362_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p) ec42542_1362_1_0 (ec42542_1362_1_105 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p) ec42542_1362_1_0 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec42542_1362_1_105 p) (ec42542_1362_1_124 p)

private theorem ec42542_1362_1_243 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135 ec42542_1362_1_3 ec42542_1362_1_59 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135 ec42542_1362_1_3 ec42542_1362_1_108 ec42542_1362_1_59 ec42542_1362_1_152

private theorem ec42542_1362_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_22 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_125 p (nat_lit 1) (ec42542_1362_1_99 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec42542_1362_1_220 p)

private theorem ec42542_1362_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_126 p) (Nat.add ec42542_1362_1_60 ec42542_1362_1_41) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec42542_1362_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.ABC.Effective.Params.H p)) (ec42542_1362_1_99 p) ec42542_1362_1_60 ec42542_1362_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec42542_1362_1_126 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ec42542_1362_1_51 (nat_lit 10) (ec42542_1362_1_125 p ec42542_1362_1_0 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec42542_1362_1_105 p) (ec42542_1362_1_124 p))) (ec42542_1362_1_122 p (nat_lit 1) (ec42542_1362_1_99 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec42542_1362_1_220 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec42542_1362_1_99 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 0) (ec42542_1362_1_98 p))

private theorem ec42542_1362_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)

private theorem ec42542_1362_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)

private theorem ec42542_1362_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_132 (ec42542_1362_1_313 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)

private theorem ec42542_1362_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)

private theorem ec42542_1362_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec42542_1362_1_314 p B)

private theorem ec42542_1362_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_14) ec42542_1362_1_202 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec42542_1362_1_14)) (Nat.mul n ec42542_1362_1_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B ec42542_1362_1_14 ec42542_1362_1_202

private theorem ec42542_1362_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1362_1_111 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p) ec42542_1362_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1362_1_99 p) (nat_lit 0) ec42542_1362_1_38 (ec42542_1362_1_129 p) (ec42542_1362_1_261 p) (nat_lit 0) ((by decide +kernel)) (ec42542_1362_1_177 p Bool.true Bool.false (ec42542_1362_1_148 p Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec42542_1362_1_126 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) (nat_lit 0) ec42542_1362_1_55 (ec42542_1362_1_127 p) (ec42542_1362_1_219 p) (ec42542_1362_1_212 p))) (ec42542_1362_1_298 p))) ((ec42542_1362_1_47 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1362_1_86 p) (ec42542_1362_1_20 p) (ec42542_1362_1_88 p) (ec42542_1362_1_4 p)))

private theorem ec42542_1362_1_333 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1362_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135 (Nat.add ec42542_1362_1_63 ec42542_1362_1_72) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1362_1_108 (nat_lit 0) (ec42542_1362_1_35 ec42542_1362_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec42542_1362_1_153) (ec42542_1362_1_149 ec42542_1362_1_3 ec42542_1362_1_108 ec42542_1362_1_59 ec42542_1362_1_152) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec42542_1362_1_153 ec42542_1362_1_63 ec42542_1362_1_72 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec42542_1362_1_153 ec42542_1362_1_53 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec42542_1362_1_153 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1362_1_31 (nat_lit 0) ec42542_1362_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec42542_1362_1_153) (ec42542_1362_1_150 (nat_lit 1) ec42542_1362_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec42542_1362_1_243) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec42542_1362_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec42542_1362_1_31) ec42542_1362_1_108 ec42542_1362_1_50 ec42542_1362_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec42542_1362_1_153 ec42542_1362_1_31 ec42542_1362_1_42 (nat_lit 10000000000) (ec42542_1362_1_149 (nat_lit 1) ec42542_1362_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec42542_1362_1_243)) (ec42542_1362_1_150 ec42542_1362_1_3 ec42542_1362_1_108 ec42542_1362_1_59 ec42542_1362_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec42542_1362_1_108 ec42542_1362_1_31 Bool.false (nat_lit 10000000000) (nat_lit 0) ec42542_1362_1_100)))

private theorem ec42542_1362_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_130 (ec42542_1362_1_312 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_130 ec42542_1362_1_12 (ec42542_1362_1_312 p B) (ec42542_1362_1_317 p B)

private theorem ec42542_1362_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_130 ec42542_1362_1_12 (ec42542_1362_1_312 p B) (ec42542_1362_1_317 p B)

private theorem ec42542_1362_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_123 (ec42542_1362_1_310 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_123 ec42542_1362_1_14 (ec42542_1362_1_310 p B) (ec42542_1362_1_336 p B)

private theorem ec42542_1362_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) ec42542_1362_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_123 ec42542_1362_1_14 (ec42542_1362_1_310 p B) (ec42542_1362_1_336 p B)

private theorem ec42542_1362_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_123 ec42542_1362_1_14 (ec42542_1362_1_310 p B) (ec42542_1362_1_336 p B)

private theorem ec42542_1362_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_121 (ec42542_1362_1_309 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_121 ec42542_1362_1_19 (ec42542_1362_1_309 p B) (ec42542_1362_1_338 p B)

private theorem ec42542_1362_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_119 (ec42542_1362_1_307 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_119 (ec42542_1362_1_91 p) (ec42542_1362_1_307 p B) (ec42542_1362_1_341 p B)

private theorem ec42542_1362_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1362_1_37 p)) ec42542_1362_1_192 → @Eq Real (ec42542_1362_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1362_1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_198 ec42542_1362_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_326 p B (ec42542_1362_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1362_1_37 p)) ec42542_1362_1_198 ec42542_1362_1_192 (ec42542_1362_1_315 p B ec42542_1362_1_119 (ec42542_1362_1_91 p) (ec42542_1362_1_307 p B) (ec42542_1362_1_341 p B))

private theorem ec42542_1362_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) ec42542_1362_1_14 ec42542_1362_1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_91 p) ec42542_1362_1_14) (Nat.add ec42542_1362_1_199 ec42542_1362_1_203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_328 p B (ec42542_1362_1_91 p) ec42542_1362_1_14 ec42542_1362_1_199 ec42542_1362_1_203 (ec42542_1362_1_316 p B ec42542_1362_1_119 (ec42542_1362_1_91 p) (ec42542_1362_1_307 p B) (ec42542_1362_1_341 p B))

private theorem ec42542_1362_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_32 ec42542_1362_1_12)) (Nat.add ec42542_1362_1_204 ec42542_1362_1_207) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_321 p B ec42542_1362_1_32 ec42542_1362_1_12 ec42542_1362_1_204 ec42542_1362_1_207 (ec42542_1362_1_329 p B (nat_lit 1) (ec42542_1362_1_340 p B)) (ec42542_1362_1_337 p B)

private theorem ec42542_1362_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_116 (ec42542_1362_1_305 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_116 (ec42542_1362_1_45 p) (ec42542_1362_1_305 p B) (ec42542_1362_1_342 p B)

private theorem ec42542_1362_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_116 (ec42542_1362_1_45 p) (ec42542_1362_1_305 p B) (ec42542_1362_1_342 p B)

private theorem ec42542_1362_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_116 (ec42542_1362_1_45 p) (ec42542_1362_1_305 p B) (ec42542_1362_1_342 p B)

private theorem ec42542_1362_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) ec42542_1362_1_19 ec42542_1362_1_201 → @Eq Real ec42542_1362_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_32 ec42542_1362_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_260 ec42542_1362_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_32 ec42542_1362_1_12) ec42542_1362_1_19 ec42542_1362_1_260 ec42542_1362_1_201 (ec42542_1362_1_345 p B)

private theorem ec42542_1362_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_45 p))) ec42542_1362_1_193 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec42542_1362_1_314 p B) (ec42542_1362_1_45 p) ec42542_1362_1_193 (ec42542_1362_1_348 p B)

private theorem ec42542_1362_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1362_1_45 p))) (Nat.mul (nat_lit 10000) ec42542_1362_1_194) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B (ec42542_1362_1_45 p) ec42542_1362_1_194 (nat_lit 10000) (ec42542_1362_1_347 p B)

private theorem ec42542_1362_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_113 (ec42542_1362_1_304 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_113 (ec42542_1362_1_92 p) (ec42542_1362_1_304 p B) (ec42542_1362_1_346 p B)

private theorem ec42542_1362_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_113 (ec42542_1362_1_92 p) (ec42542_1362_1_304 p B) (ec42542_1362_1_346 p B)

private theorem ec42542_1362_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_113 (ec42542_1362_1_92 p) (ec42542_1362_1_304 p B) (ec42542_1362_1_346 p B)

private theorem ec42542_1362_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_56 p) ec42542_1362_1_183 → @Eq Real (ec42542_1362_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_193 ec42542_1362_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_45 p)) (ec42542_1362_1_56 p) ec42542_1362_1_193 ec42542_1362_1_183 (ec42542_1362_1_350 p B)

private theorem ec42542_1362_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_92 p) ec42542_1362_1_191 → @Eq Real (ec42542_1362_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1362_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_197 ec42542_1362_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1362_1_45 p)) (ec42542_1362_1_92 p) ec42542_1362_1_197 ec42542_1362_1_191 (ec42542_1362_1_351 p B)

private theorem ec42542_1362_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_92 p))) (Nat.mul (nat_lit 65536) ec42542_1362_1_189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B (ec42542_1362_1_92 p) ec42542_1362_1_189 (nat_lit 65536) (ec42542_1362_1_353 p B)

private theorem ec42542_1362_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_37 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_109 (ec42542_1362_1_37 p) (ec42542_1362_1_302 p B) (ec42542_1362_1_352 p B)

private theorem ec42542_1362_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_37 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_109 (ec42542_1362_1_37 p) (ec42542_1362_1_302 p B) (ec42542_1362_1_352 p B)

private theorem ec42542_1362_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_109 (ec42542_1362_1_302 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_109 (ec42542_1362_1_37 p) (ec42542_1362_1_302 p B) (ec42542_1362_1_352 p B)

private theorem ec42542_1362_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_82 p) ec42542_1362_1_49) ec42542_1362_1_218 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_82 p) ec42542_1362_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_195 ec42542_1362_1_218) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_322 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_82 p) ec42542_1362_1_49) ec42542_1362_1_195 ec42542_1362_1_218 (ec42542_1362_1_357 p B)

private theorem ec42542_1362_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_91 p) ec42542_1362_1_14) (Nat.add ec42542_1362_1_199 ec42542_1362_1_203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_344 p B (ec42542_1362_1_339 p B)

private theorem ec42542_1362_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1362_1_37 p)) (Nat.mul (nat_lit 214) ec42542_1362_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_319 p B (ec42542_1362_1_37 p) ec42542_1362_1_186 (nat_lit 214) (ec42542_1362_1_359 p B)

private theorem ec42542_1362_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1362_1_37 p))) (Nat.mul (nat_lit 300) ec42542_1362_1_187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B (ec42542_1362_1_37 p) ec42542_1362_1_187 (nat_lit 300) (ec42542_1362_1_358 p B)

private theorem ec42542_1362_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_107 (ec42542_1362_1_90 p) (ec42542_1362_1_301 p B) (ec42542_1362_1_360 p B)

private theorem ec42542_1362_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_107 (ec42542_1362_1_301 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_107 (ec42542_1362_1_90 p) (ec42542_1362_1_301 p B) (ec42542_1362_1_360 p B)

private theorem ec42542_1362_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_107 (ec42542_1362_1_90 p) (ec42542_1362_1_301 p B) (ec42542_1362_1_360 p B)

private theorem ec42542_1362_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_90 p) ec42542_1362_1_185 → @Eq Real (ec42542_1362_1_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1362_1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_190 ec42542_1362_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1362_1_37 p)) (ec42542_1362_1_90 p) ec42542_1362_1_190 ec42542_1362_1_185 (ec42542_1362_1_364 p B)

private theorem ec42542_1362_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_90 p))) (Nat.mul (nat_lit 65536) ec42542_1362_1_184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B (ec42542_1362_1_90 p) ec42542_1362_1_184 (nat_lit 65536) (ec42542_1362_1_367 p B)

private theorem ec42542_1362_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_56 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_104 (ec42542_1362_1_56 p) (ec42542_1362_1_300 p B) (ec42542_1362_1_366 p B)

private theorem ec42542_1362_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_104 (ec42542_1362_1_56 p) (ec42542_1362_1_300 p B) (ec42542_1362_1_366 p B)

private theorem ec42542_1362_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_104 (ec42542_1362_1_300 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_104 (ec42542_1362_1_56 p) (ec42542_1362_1_300 p B) (ec42542_1362_1_366 p B)

private theorem ec42542_1362_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_80 p) ec42542_1362_1_49) ec42542_1362_1_217 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_80 p) ec42542_1362_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_188 ec42542_1362_1_217) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_322 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_80 p) ec42542_1362_1_49) ec42542_1362_1_188 ec42542_1362_1_217 (ec42542_1362_1_369 p B)

private theorem ec42542_1362_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1362_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_32 ec42542_1362_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_260 ec42542_1362_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_349 p B (ec42542_1362_1_316 p B ec42542_1362_1_121 ec42542_1362_1_19 (ec42542_1362_1_309 p B) (ec42542_1362_1_338 p B))

private theorem ec42542_1362_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_260 ec42542_1362_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_374 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec42542_1362_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_103 (ec42542_1362_1_297 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_103 (ec42542_1362_1_102 p) (ec42542_1362_1_297 p B) (ec42542_1362_1_372 p B)

private theorem ec42542_1362_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_103 (ec42542_1362_1_102 p) (ec42542_1362_1_297 p B) (ec42542_1362_1_372 p B)

private theorem ec42542_1362_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_103 (ec42542_1362_1_102 p) (ec42542_1362_1_297 p B) (ec42542_1362_1_372 p B)

private theorem ec42542_1362_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_278 Bool.false (nat_lit 12799) (ec42542_1362_1_375 p B)

private theorem ec42542_1362_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_56 p)) ec42542_1362_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_102 p) (ec42542_1362_1_56 p))) (Nat.add ec42542_1362_1_181 ec42542_1362_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_321 p B (ec42542_1362_1_102 p) (ec42542_1362_1_56 p) ec42542_1362_1_181 ec42542_1362_1_182 (ec42542_1362_1_377 p B)

private theorem ec42542_1362_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_101 (ec42542_1362_1_120 p) (ec42542_1362_1_292 p B) (ec42542_1362_1_376 p B)

private theorem ec42542_1362_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_101 (ec42542_1362_1_120 p) (ec42542_1362_1_292 p B) (ec42542_1362_1_376 p B)

private theorem ec42542_1362_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_101 (ec42542_1362_1_292 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_101 (ec42542_1362_1_120 p) (ec42542_1362_1_292 p B) (ec42542_1362_1_376 p B)

private theorem ec42542_1362_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_236 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_279 ec42542_1362_1_236) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_279 ec42542_1362_1_236 Bool.false Bool.false (ec42542_1362_1_379 p B)

private theorem ec42542_1362_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_5 B) ec42542_1362_1_151 → @LT.lt Real Real.instLT (ec42542_1362_1_120 p) (ec42542_1362_1_5 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_176 ec42542_1362_1_151) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_322 p B (ec42542_1362_1_120 p) (ec42542_1362_1_5 B) ec42542_1362_1_176 ec42542_1362_1_151 (ec42542_1362_1_382 p B)

private theorem ec42542_1362_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_15 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_97 (ec42542_1362_1_15 p) (ec42542_1362_1_288 p B) (ec42542_1362_1_383 p B)

private theorem ec42542_1362_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_15 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_97 (ec42542_1362_1_15 p) (ec42542_1362_1_288 p B) (ec42542_1362_1_383 p B)

private theorem ec42542_1362_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_97 (ec42542_1362_1_288 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_97 (ec42542_1362_1_15 p) (ec42542_1362_1_288 p B) (ec42542_1362_1_383 p B)

private theorem ec42542_1362_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_19) ec42542_1362_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_15 p) ec42542_1362_1_19)) (Nat.add ec42542_1362_1_175 ec42542_1362_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_321 p B (ec42542_1362_1_15 p) ec42542_1362_1_19 ec42542_1362_1_175 ec42542_1362_1_200 (ec42542_1362_1_387 p B)

private theorem ec42542_1362_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_18 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_95 (ec42542_1362_1_18 p) (ec42542_1362_1_287 p B) (ec42542_1362_1_388 p B)

private theorem ec42542_1362_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_95 (ec42542_1362_1_287 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_95 (ec42542_1362_1_18 p) (ec42542_1362_1_287 p B) (ec42542_1362_1_388 p B)

private theorem ec42542_1362_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_18 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_95 (ec42542_1362_1_18 p) (ec42542_1362_1_287 p B) (ec42542_1362_1_388 p B)

private theorem ec42542_1362_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec42542_1362_1_18 p))) (Nat.mul (nat_lit 1000) ec42542_1362_1_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B (ec42542_1362_1_18 p) ec42542_1362_1_171 (nat_lit 1000) (ec42542_1362_1_390 p B)

private theorem ec42542_1362_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_85 (ec42542_1362_1_283 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_85 (ec42542_1362_1_78 p) (ec42542_1362_1_283 p B) (ec42542_1362_1_391 p B)

private theorem ec42542_1362_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_85 (ec42542_1362_1_78 p) (ec42542_1362_1_283 p B) (ec42542_1362_1_391 p B)

private theorem ec42542_1362_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_85 (ec42542_1362_1_78 p) (ec42542_1362_1_283 p B) (ec42542_1362_1_391 p B)

private theorem ec42542_1362_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1362_1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_198 ec42542_1362_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_343 p B (ec42542_1362_1_363 p B)

private theorem ec42542_1362_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_198 ec42542_1362_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_397 p B (ec42542_1362_1_68 p).2.1

private theorem ec42542_1362_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1362_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_197 ec42542_1362_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_356 p B (ec42542_1362_1_354 p B)

private theorem ec42542_1362_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_197 ec42542_1362_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_399 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec42542_1362_1_20 p) ec42542_1362_1_23 ((by decide +kernel))).2.2.1

private theorem ec42542_1362_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_78 p) ec42542_1362_1_169 → @Eq Real (ec42542_1362_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec42542_1362_1_18 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_174 ec42542_1362_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec42542_1362_1_18 p)) (ec42542_1362_1_78 p) ec42542_1362_1_174 ec42542_1362_1_169 (ec42542_1362_1_393 p B)

private theorem ec42542_1362_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_15 p) ec42542_1362_1_173 → @Eq Real (ec42542_1362_1_15 p) (ec42542_1362_1_78 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_170 ec42542_1362_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (ec42542_1362_1_78 p) (ec42542_1362_1_15 p) ec42542_1362_1_170 ec42542_1362_1_173 (ec42542_1362_1_396 p B)

private theorem ec42542_1362_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_79 (ec42542_1362_1_281 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_79 (ec42542_1362_1_82 p) (ec42542_1362_1_281 p B) (ec42542_1362_1_394 p B)

private theorem ec42542_1362_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_82 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_79 (ec42542_1362_1_82 p) (ec42542_1362_1_281 p B) (ec42542_1362_1_394 p B)

private theorem ec42542_1362_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_79 (ec42542_1362_1_82 p) (ec42542_1362_1_281 p B) (ec42542_1362_1_394 p B)

private theorem ec42542_1362_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_255 Bool.false (nat_lit 12799) (ec42542_1362_1_398 p B)

private theorem ec42542_1362_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 838860799999)) ec42542_1362_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_254 Bool.false (nat_lit 838860799999) (ec42542_1362_1_400 p B)

private theorem ec42542_1362_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) ec42542_1362_1_49 ec42542_1362_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_82 p) ec42542_1362_1_49) (Nat.add ec42542_1362_1_168 ec42542_1362_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_328 p B (ec42542_1362_1_82 p) ec42542_1362_1_49 ec42542_1362_1_168 ec42542_1362_1_138 (ec42542_1362_1_404 p B)

private theorem ec42542_1362_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_94 p) ec42542_1362_1_166 → @Eq Real (ec42542_1362_1_94 p) (ec42542_1362_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_167 ec42542_1362_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (ec42542_1362_1_82 p) (ec42542_1362_1_94 p) ec42542_1362_1_167 ec42542_1362_1_166 (ec42542_1362_1_405 p B)

private theorem ec42542_1362_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_73 (ec42542_1362_1_94 p) (ec42542_1362_1_275 p B) (ec42542_1362_1_403 p B)

private theorem ec42542_1362_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_73 (ec42542_1362_1_275 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_73 (ec42542_1362_1_94 p) (ec42542_1362_1_275 p B) (ec42542_1362_1_403 p B)

private theorem ec42542_1362_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_73 (ec42542_1362_1_94 p) (ec42542_1362_1_275 p B) (ec42542_1362_1_403 p B)

private theorem ec42542_1362_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_256 ec42542_1362_1_253) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_256 ec42542_1362_1_253 Bool.false Bool.false (ec42542_1362_1_406 p B)

private theorem ec42542_1362_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_18 p) ec42542_1362_1_172 → @LE.le Real Real.instLE (ec42542_1362_1_94 p) (ec42542_1362_1_18 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_165 ec42542_1362_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_320 p B (ec42542_1362_1_94 p) (ec42542_1362_1_18 p) ec42542_1362_1_165 ec42542_1362_1_172 (ec42542_1362_1_412 p B)

private theorem ec42542_1362_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_69 (ec42542_1362_1_267 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_69 (ec42542_1362_1_80 p) (ec42542_1362_1_267 p B) (ec42542_1362_1_411 p B)

private theorem ec42542_1362_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_69 (ec42542_1362_1_80 p) (ec42542_1362_1_267 p B) (ec42542_1362_1_411 p B)

private theorem ec42542_1362_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_69 (ec42542_1362_1_80 p) (ec42542_1362_1_267 p B) (ec42542_1362_1_411 p B)

private theorem ec42542_1362_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) ec42542_1362_1_49 ec42542_1362_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_80 p) ec42542_1362_1_49) (Nat.add ec42542_1362_1_163 ec42542_1362_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_328 p B (ec42542_1362_1_80 p) ec42542_1362_1_49 ec42542_1362_1_163 ec42542_1362_1_138 (ec42542_1362_1_417 p B)

private theorem ec42542_1362_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_93 p) ec42542_1362_1_161 → @Eq Real (ec42542_1362_1_93 p) (ec42542_1362_1_80 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_164 ec42542_1362_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (ec42542_1362_1_80 p) (ec42542_1362_1_93 p) ec42542_1362_1_164 ec42542_1362_1_161 (ec42542_1362_1_416 p B)

private theorem ec42542_1362_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_67 (ec42542_1362_1_258 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_67 (ec42542_1362_1_93 p) (ec42542_1362_1_258 p B) (ec42542_1362_1_415 p B)

private theorem ec42542_1362_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_67 (ec42542_1362_1_93 p) (ec42542_1362_1_258 p B) (ec42542_1362_1_415 p B)

private theorem ec42542_1362_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_67 (ec42542_1362_1_93 p) (ec42542_1362_1_258 p B) (ec42542_1362_1_415 p B)

private theorem ec42542_1362_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_15 p) ec42542_1362_1_19)) (Nat.add ec42542_1362_1_175 ec42542_1362_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_389 p B (ec42542_1362_1_315 p B ec42542_1362_1_121 ec42542_1362_1_19 (ec42542_1362_1_309 p B) (ec42542_1362_1_338 p B))

private theorem ec42542_1362_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_193 ec42542_1362_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_355 p B (ec42542_1362_1_371 p B)

private theorem ec42542_1362_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_193 ec42542_1362_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_424 p B (ec42542_1362_1_39 p).1

private theorem ec42542_1362_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_65 ec42542_1362_1_16 (ec42542_1362_1_247 p B) (ec42542_1362_1_420 p B)

private theorem ec42542_1362_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_65 (ec42542_1362_1_247 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_65 ec42542_1362_1_16 (ec42542_1362_1_247 p B) (ec42542_1362_1_420 p B)

private theorem ec42542_1362_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) ec42542_1362_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_65 ec42542_1362_1_16 (ec42542_1362_1_247 p B) (ec42542_1362_1_420 p B)

private theorem ec42542_1362_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_45 p) ec42542_1362_1_193 → @LE.le Real Real.instLE (ec42542_1362_1_93 p) (ec42542_1362_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_162 ec42542_1362_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_320 p B (ec42542_1362_1_93 p) (ec42542_1362_1_45 p) ec42542_1362_1_162 ec42542_1362_1_193 (ec42542_1362_1_422 p B)

private theorem ec42542_1362_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_102 p) ec42542_1362_1_180 → @Eq Real (ec42542_1362_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_15 p) ec42542_1362_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_249 ec42542_1362_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_15 p) ec42542_1362_1_19) (ec42542_1362_1_102 p) ec42542_1362_1_249 ec42542_1362_1_180 (ec42542_1362_1_423 p B)

private theorem ec42542_1362_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_250 Bool.false (nat_lit 12799) (ec42542_1362_1_425 p B)

private theorem ec42542_1362_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1362_1_37 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_190 ec42542_1362_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_368 p B (ec42542_1362_1_365 p B)

private theorem ec42542_1362_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_190 ec42542_1362_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_432 p B (ec42542_1362_1_40 p ec42542_1362_1_29 ((by decide +kernel))).2.2.1

private theorem ec42542_1362_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) ec42542_1362_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_61 ec42542_1362_1_13 (ec42542_1362_1_232 p B) (ec42542_1362_1_427 p B)

private theorem ec42542_1362_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_61 ec42542_1362_1_13 (ec42542_1362_1_232 p B) (ec42542_1362_1_427 p B)

private theorem ec42542_1362_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_61 (ec42542_1362_1_232 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_61 ec42542_1362_1_13 (ec42542_1362_1_232 p B) (ec42542_1362_1_427 p B)

private theorem ec42542_1362_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 549755813887161139199)) ec42542_1362_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_251 Bool.false (nat_lit 549755813887161139199) (ec42542_1362_1_433 p B)

private theorem ec42542_1362_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_52 (ec42542_1362_1_196 B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_52 (ec42542_1362_1_131 p) (ec42542_1362_1_196 B) (ec42542_1362_1_436 p B)

private theorem ec42542_1362_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_52 (ec42542_1362_1_131 p) (ec42542_1362_1_196 B) (ec42542_1362_1_436 p B)

private theorem ec42542_1362_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_52 (ec42542_1362_1_131 p) (ec42542_1362_1_196 B) (ec42542_1362_1_436 p B)

private theorem ec42542_1362_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) ec42542_1362_1_112 ec42542_1362_1_144 → @Eq Real ec42542_1362_1_112 ec42542_1362_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_158 ec42542_1362_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B ec42542_1362_1_13 ec42542_1362_1_112 ec42542_1362_1_158 ec42542_1362_1_144 (ec42542_1362_1_435 p B)

private theorem ec42542_1362_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_44 ec42542_1362_1_179 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_44 (ec42542_1362_1_5 B) ec42542_1362_1_179 (ec42542_1362_1_438 p B)

private theorem ec42542_1362_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (ec42542_1362_1_5 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_44 (ec42542_1362_1_5 B) ec42542_1362_1_179 (ec42542_1362_1_438 p B)

private theorem ec42542_1362_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1362_1_5 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_44 (ec42542_1362_1_5 B) ec42542_1362_1_179 (ec42542_1362_1_438 p B)

private theorem ec42542_1362_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_252 ec42542_1362_1_257) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_252 ec42542_1362_1_257 Bool.false Bool.false (ec42542_1362_1_437 p B)

private theorem ec42542_1362_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_91 p) ec42542_1362_1_14) ec42542_1362_1_259 → @Eq Real (ec42542_1362_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_91 p) ec42542_1362_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_155 ec42542_1362_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_326 p B (ec42542_1362_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_91 p) ec42542_1362_1_14) ec42542_1362_1_155 ec42542_1362_1_259 (ec42542_1362_1_440 p B)

private theorem ec42542_1362_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_25 ec42542_1362_1_110 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_25 ec42542_1362_1_112 ec42542_1362_1_110 (ec42542_1362_1_442 p B)

private theorem ec42542_1362_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_25 ec42542_1362_1_112 ec42542_1362_1_110 (ec42542_1362_1_442 p B)

private theorem ec42542_1362_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) ec42542_1362_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_25 ec42542_1362_1_112 ec42542_1362_1_110 (ec42542_1362_1_442 p B)

private theorem ec42542_1362_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_131 p) ec42542_1362_1_156 → @LE.le Real Real.instLE (ec42542_1362_1_5 B) (ec42542_1362_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_154 ec42542_1362_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_320 p B (ec42542_1362_1_5 B) (ec42542_1362_1_131 p) ec42542_1362_1_154 ec42542_1362_1_156 (ec42542_1362_1_444 p B)

private theorem ec42542_1362_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1362_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1362_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_209 ec42542_1362_1_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1362_1_12) ec42542_1362_1_16 ec42542_1362_1_209 ec42542_1362_1_160 (ec42542_1362_1_324 p B ec42542_1362_1_12 ec42542_1362_1_207 (nat_lit 10) (ec42542_1362_1_337 p B)) (ec42542_1362_1_428 p B)

private theorem ec42542_1362_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_209 ec42542_1362_1_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_451 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec42542_1362_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) ec42542_1362_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 ec42542_1362_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B ec42542_1362_1_6 ec42542_1362_1_77 ec42542_1362_1_57 (ec42542_1362_1_447 p B)

private theorem ec42542_1362_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 ec42542_1362_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B ec42542_1362_1_6 ec42542_1362_1_77 ec42542_1362_1_57 (ec42542_1362_1_447 p B)

private theorem ec42542_1362_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) ec42542_1362_1_6 ec42542_1362_1_57 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_318 p B ec42542_1362_1_6 ec42542_1362_1_77 ec42542_1362_1_57 (ec42542_1362_1_447 p B)

private theorem ec42542_1362_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_37 p) ec42542_1362_1_186 → @LE.le Real Real.instLE ec42542_1362_1_112 (ec42542_1362_1_37 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_145 ec42542_1362_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_320 p B ec42542_1362_1_112 (ec42542_1362_1_37 p) ec42542_1362_1_145 ec42542_1362_1_186 (ec42542_1362_1_448 p B)

private theorem ec42542_1362_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_102 p) (ec42542_1362_1_56 p))) (Nat.add ec42542_1362_1_181 ec42542_1362_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_380 p B (ec42542_1362_1_370 p B)

private theorem ec42542_1362_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 164926744166148339020799)) ec42542_1362_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_244 Bool.false (nat_lit 164926744166148339020799) (ec42542_1362_1_452 p B)

private theorem ec42542_1362_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1362_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_315 p B (nat_lit 1) ec42542_1362_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52853489688039954705749972)) (ec42542_1362_1_455 p B)

private theorem ec42542_1362_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)) ec42542_1362_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_316 p B (nat_lit 1) ec42542_1362_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52853489688039954705749972)) (ec42542_1362_1_455 p B)

private theorem ec42542_1362_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1362_1_77) (Nat.mul (nat_lit 100) ec42542_1362_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_319 p B ec42542_1362_1_77 ec42542_1362_1_139 (nat_lit 100) (ec42542_1362_1_453 p B)

private theorem ec42542_1362_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1362_1_77)) (Nat.mul (nat_lit 594) ec42542_1362_1_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B ec42542_1362_1_77 ec42542_1362_1_141 (nat_lit 594) (ec42542_1362_1_454 p B)

private theorem ec42542_1362_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) ec42542_1362_1_14 ec42542_1362_1_203 → @Eq Real ec42542_1362_1_14 ec42542_1362_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_141 ec42542_1362_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B ec42542_1362_1_77 ec42542_1362_1_14 ec42542_1362_1_141 ec42542_1362_1_203 (ec42542_1362_1_454 p B)

private theorem ec42542_1362_1_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_34 ec42542_1362_1_16)) (Nat.add ec42542_1362_1_206 ec42542_1362_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_321 p B ec42542_1362_1_34 ec42542_1362_1_16 ec42542_1362_1_206 ec42542_1362_1_159 (ec42542_1362_1_329 p B (nat_lit 10) (ec42542_1362_1_340 p B)) (ec42542_1362_1_426 p B)

private theorem ec42542_1362_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec42542_1362_1_31) (Nat.mul (nat_lit 1048576) ec42542_1362_1_137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_319 p B ec42542_1362_1_31 ec42542_1362_1_137 (nat_lit 1048576) (ec42542_1362_1_460 p B)

private theorem ec42542_1362_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1362_1_31)) (Nat.mul (nat_lit 69) ec42542_1362_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_324 p B ec42542_1362_1_31 ec42542_1362_1_136 (nat_lit 69) (ec42542_1362_1_459 p B)

private theorem ec42542_1362_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (ec42542_1362_1_120 p) ec42542_1362_1_178 → @Eq Real (ec42542_1362_1_120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_102 p) (ec42542_1362_1_56 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_245 ec42542_1362_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_102 p) (ec42542_1362_1_56 p)) (ec42542_1362_1_120 p) ec42542_1362_1_245 ec42542_1362_1_178 (ec42542_1362_1_457 p B)

private theorem ec42542_1362_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1362_1_12) ec42542_1362_1_208 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1362_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1362_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_146 ec42542_1362_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_320 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1362_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1362_1_12) ec42542_1362_1_146 ec42542_1362_1_208 (ec42542_1362_1_462 p B)

private theorem ec42542_1362_1_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_246 ec42542_1362_1_280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_246 ec42542_1362_1_280 Bool.false Bool.false (ec42542_1362_1_458 p B)

private theorem ec42542_1362_1_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) ec42542_1362_1_13 ec42542_1362_1_157 → @Eq Real ec42542_1362_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_34 ec42542_1362_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_242 ec42542_1362_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_323 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_34 ec42542_1362_1_16) ec42542_1362_1_13 ec42542_1362_1_242 ec42542_1362_1_157 (ec42542_1362_1_464 p B)

private theorem ec42542_1362_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1362_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add (nat_lit 0) ec42542_1362_1_137) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_322 p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1362_1_31 (nat_lit 0) ec42542_1362_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec42542_1362_1_314 p B)) (ec42542_1362_1_460 p B)

private theorem ec42542_1362_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add (nat_lit 0) ec42542_1362_1_137) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_471 p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec42542_1362_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1362_1_77) ec42542_1362_1_143 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1362_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1362_1_77) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_142 ec42542_1362_1_143) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_322 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1362_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1362_1_77) ec42542_1362_1_142 ec42542_1362_1_143 (ec42542_1362_1_466 p B)

private theorem ec42542_1362_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 3769701385614618056637792)) ec42542_1362_1_140) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_140 Bool.true (nat_lit 3769701385614618056637792) (ec42542_1362_1_472 p B)

private theorem ec42542_1362_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (ec42542_1362_1_93 p) (ec42542_1362_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_162 ec42542_1362_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_429 p B (ec42542_1362_1_348 p B)

private theorem ec42542_1362_1_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_162 ec42542_1362_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_475 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec42542_1362_1_86 p) (ec42542_1362_1_20 p) (ec42542_1362_1_4 p) (ec42542_1362_1_88 p))

private theorem ec42542_1362_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_211 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_147 ec42542_1362_1_211) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_147 ec42542_1362_1_211 Bool.true Bool.true (ec42542_1362_1_474 p B)

private theorem ec42542_1362_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1362_1_14 ec42542_1362_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_141 ec42542_1362_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_463 p B (ec42542_1362_1_339 p B)

private theorem ec42542_1362_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_141 ec42542_1362_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_478 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec42542_1362_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 8388607999987199)) ec42542_1362_1_238) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_238 Bool.false (nat_lit 8388607999987199) (ec42542_1362_1_476 p B)

private theorem ec42542_1362_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1362_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1362_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_146 ec42542_1362_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_468 p B (ec42542_1362_1_319 p B ec42542_1362_1_12 ec42542_1362_1_205 (nat_lit 256) (ec42542_1362_1_316 p B ec42542_1362_1_130 ec42542_1362_1_12 (ec42542_1362_1_312 p B) (ec42542_1362_1_317 p B)))

private theorem ec42542_1362_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_146 ec42542_1362_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_481 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec42542_1362_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 1649267441661483390207999)) ec42542_1362_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_233 Bool.false (nat_lit 1649267441661483390207999) (ec42542_1362_1_479 p B)

private theorem ec42542_1362_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 6442450943990169493049)) ec42542_1362_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_239 Bool.false (nat_lit 6442450943990169493049) (ec42542_1362_1_482 p B)

private theorem ec42542_1362_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_241 ec42542_1362_1_282) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_241 ec42542_1362_1_282 Bool.false Bool.false (ec42542_1362_1_484 p B)

private theorem ec42542_1362_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_15 p) (ec42542_1362_1_78 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_170 ec42542_1362_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_402 p B (ec42542_1362_1_386 p B)

private theorem ec42542_1362_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_170 ec42542_1362_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_486 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec42542_1362_1_75 p) (ec42542_1362_1_17 p))

private theorem ec42542_1362_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_231 Bool.false (nat_lit 12799) (ec42542_1362_1_487 p B)

private theorem ec42542_1362_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_91 p) ec42542_1362_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_155 ec42542_1362_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_446 p B (ec42542_1362_1_362 p B)

private theorem ec42542_1362_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_15 p) ec42542_1362_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_249 ec42542_1362_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_430 p B (ec42542_1362_1_378 p B)

private theorem ec42542_1362_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec42542_1362_1_18 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_174 ec42542_1362_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_401 p B (ec42542_1362_1_395 p B)

private theorem ec42542_1362_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_174 ec42542_1362_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_491 p B (ec42542_1362_1_64 p).2.1

private theorem ec42542_1362_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_249 ec42542_1362_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_490 p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec42542_1362_1_99 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) (ec42542_1362_1_98 p) ((by decide +kernel))).1 (ec42542_1362_1_212 p))

private theorem ec42542_1362_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_276 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_237 ec42542_1362_1_276) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_237 ec42542_1362_1_276 Bool.false Bool.false (ec42542_1362_1_488 p B)

private theorem ec42542_1362_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE ec42542_1362_1_112 (ec42542_1362_1_37 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_145 ec42542_1362_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_456 p B (ec42542_1362_1_359 p B)

private theorem ec42542_1362_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_155 ec42542_1362_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_489 p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec42542_1362_1_128 p) (ec42542_1362_1_81 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec42542_1362_1_76 (ec42542_1362_1_81 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec42542_1362_1_68 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1362_1_108 (ec42542_1362_1_26 p) ec42542_1362_1_333 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1)))

private theorem ec42542_1362_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_234 Bool.false (nat_lit 12799) (ec42542_1362_1_492 p B)

private theorem ec42542_1362_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_273 Bool.false (nat_lit 12799) (ec42542_1362_1_493 p B)

private theorem ec42542_1362_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (ec42542_1362_1_94 p) (ec42542_1362_1_18 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_165 ec42542_1362_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_414 p B (ec42542_1362_1_392 p B)

private theorem ec42542_1362_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_165 ec42542_1362_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_499 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec42542_1362_1_83 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec42542_1362_1_11 p) (ec42542_1362_1_89 p))

private theorem ec42542_1362_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_145 ec42542_1362_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_495 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec42542_1362_1_108 (ec42542_1362_1_26 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec42542_1362_1_333)

private theorem ec42542_1362_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_271 Bool.false (nat_lit 12799) (ec42542_1362_1_496 p B)

private theorem ec42542_1362_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_235 ec42542_1362_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_235 ec42542_1362_1_285 Bool.false Bool.false (ec42542_1362_1_497 p B)

private theorem ec42542_1362_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_224 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_274 ec42542_1362_1_224) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_274 ec42542_1362_1_224 Bool.false Bool.true (ec42542_1362_1_498 p B)

private theorem ec42542_1362_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799999)) ec42542_1362_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_228 Bool.false (nat_lit 12799999) (ec42542_1362_1_500 p B)

private theorem ec42542_1362_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 164926744166148339020799)) ec42542_1362_1_226) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_226 Bool.false (nat_lit 164926744166148339020799) (ec42542_1362_1_501 p B)

private theorem ec42542_1362_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_272 ec42542_1362_1_270) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_272 ec42542_1362_1_270 Bool.false Bool.false (ec42542_1362_1_502 p B)

private theorem ec42542_1362_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_94 p) (ec42542_1362_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_167 ec42542_1362_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_409 p B (ec42542_1362_1_410 p B)

private theorem ec42542_1362_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_289 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_230 ec42542_1362_1_289) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_230 ec42542_1362_1_289 Bool.false Bool.true (ec42542_1362_1_505 p B)

private theorem ec42542_1362_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_167 ec42542_1362_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_508 p B (ec42542_1362_1_87 p).2

private theorem ec42542_1362_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_240 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_229 ec42542_1362_1_240) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_229 ec42542_1362_1_240 Bool.false Bool.false (ec42542_1362_1_506 p B)

private theorem ec42542_1362_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799999)) ec42542_1362_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_225 Bool.false (nat_lit 12799999) (ec42542_1362_1_510 p B)

private theorem ec42542_1362_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (ec42542_1362_1_120 p) (ec42542_1362_1_5 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_176 ec42542_1362_1_151) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_385 p B (ec42542_1362_1_443 p B)

private theorem ec42542_1362_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_256 ec42542_1362_1_253) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_413 p B (ec42542_1362_1_431 p B)

private theorem ec42542_1362_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_102 p) (ec42542_1362_1_56 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_245 ec42542_1362_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_467 p B (ec42542_1362_1_381 p B)

private theorem ec42542_1362_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1362_1_93 p) (ec42542_1362_1_80 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_164 ec42542_1362_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_419 p B (ec42542_1362_1_421 p B)

private theorem ec42542_1362_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_164 ec42542_1362_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_516 p B (ec42542_1362_1_84 p).2

private theorem ec42542_1362_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_245 ec42542_1362_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_515 p B ((ec42542_1362_1_115 p).2.2.2.2.2.2.1 (ec42542_1362_1_332 p))

private theorem ec42542_1362_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 8388607999987199)) ec42542_1362_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_221 Bool.false (nat_lit 8388607999987199) (ec42542_1362_1_517 p B)

private theorem ec42542_1362_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_284 ec42542_1362_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_284 ec42542_1362_1_291 Bool.false Bool.false (ec42542_1362_1_514 p B)

private theorem ec42542_1362_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_252 ec42542_1362_1_257) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_445 p B (ec42542_1362_1_407 p B)

private theorem ec42542_1362_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799)) ec42542_1362_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_269 Bool.false (nat_lit 12799) (ec42542_1362_1_518 p B)

private theorem ec42542_1362_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_222 ec42542_1362_1_227) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_222 ec42542_1362_1_227 Bool.false Bool.false (ec42542_1362_1_519 p B)

private theorem ec42542_1362_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_279 ec42542_1362_1_236) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_384 p B (ec42542_1362_1_483 p B)

private theorem ec42542_1362_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_82 p) ec42542_1362_1_49) (Nat.add ec42542_1362_1_168 ec42542_1362_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_408 p B (ec42542_1362_1_465 p B)

private theorem ec42542_1362_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1362_1_314 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_80 p) ec42542_1362_1_49) (Nat.add ec42542_1362_1_163 ec42542_1362_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_418 p B (ec42542_1362_1_465 p B)

private theorem ec42542_1362_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1362_1_112 ec42542_1362_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_158 ec42542_1362_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_441 p B (ec42542_1362_1_449 p B)

private theorem ec42542_1362_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_158 ec42542_1362_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_527 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec42542_1362_1_108 Bool.false (nat_lit 10000000000) (nat_lit 1) ec42542_1362_1_100)

private theorem ec42542_1362_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (ec42542_1362_1_5 B) (ec42542_1362_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_154 ec42542_1362_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_450 p B (ec42542_1362_1_439 p B)

private theorem ec42542_1362_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 164926744166148339020799)) ec42542_1362_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_213 Bool.false (nat_lit 164926744166148339020799) (ec42542_1362_1_528 p B)

private theorem ec42542_1362_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_215 ec42542_1362_1_268) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_215 ec42542_1362_1_268 Bool.false Bool.false (ec42542_1362_1_530 p B)

private theorem ec42542_1362_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1362_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1362_1_34 ec42542_1362_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_242 ec42542_1362_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_470 p B (ec42542_1362_1_434 p B)

private theorem ec42542_1362_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_242 ec42542_1362_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_532 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec42542_1362_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 164926744166148339020799)) ec42542_1362_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_266 Bool.false (nat_lit 164926744166148339020799) (ec42542_1362_1_533 p B)

private theorem ec42542_1362_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1362_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1362_1_77) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_142 ec42542_1362_1_143) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_473 p B (ec42542_1362_1_461 p B)

private theorem ec42542_1362_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_142 ec42542_1362_1_143) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_535 p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec42542_1362_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 54760833023916440690796)) ec42542_1362_1_210) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_210 Bool.true (nat_lit 54760833023916440690796) (ec42542_1362_1_536 p B)

private theorem ec42542_1362_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_82 p) ec42542_1362_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_195 ec42542_1362_1_218) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_361 p B (ec42542_1362_1_525 p B)

private theorem ec42542_1362_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_195 ec42542_1362_1_218) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_538 p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec42542_1362_1_82 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec42542_1362_1_20 p) ec42542_1362_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec42542_1362_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 12799999)) ec42542_1362_1_264) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_264 Bool.true (nat_lit 12799999) (ec42542_1362_1_539 p B)

private theorem ec42542_1362_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1362_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1362_1_80 p) ec42542_1362_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_188 ec42542_1362_1_217) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_373 p B (ec42542_1362_1_526 p B)

private theorem ec42542_1362_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_188 ec42542_1362_1_217) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_541 p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec42542_1362_1_80 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec42542_1362_1_26 p) ec42542_1362_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec42542_1362_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ (nat_lit 8388607999987199)) ec42542_1362_1_262) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B ec42542_1362_1_262 Bool.true (nat_lit 8388607999987199) (ec42542_1362_1_542 p B)

private theorem ec42542_1362_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_265 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_263 ec42542_1362_1_265) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_263 ec42542_1362_1_265 Bool.true Bool.true (ec42542_1362_1_543 p B)

private theorem ec42542_1362_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_229 ec42542_1362_1_240) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_511 p B (ec42542_1362_1_480 p B)

private theorem ec42542_1362_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_235 ec42542_1362_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_503 p B (ec42542_1362_1_521 p B)

private theorem ec42542_1362_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_272 ec42542_1362_1_270) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_507 p B (ec42542_1362_1_522 p B)

private theorem ec42542_1362_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_296 ec42542_1362_1_306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_296 ec42542_1362_1_306 Bool.false Bool.false (ec42542_1362_1_546 p B)

private theorem ec42542_1362_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_286 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_294 ec42542_1362_1_286) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_294 ec42542_1362_1_286 Bool.false Bool.true (ec42542_1362_1_547 p B)

private theorem ec42542_1362_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_222 ec42542_1362_1_227) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_523 p B (ec42542_1362_1_512 p B)

private theorem ec42542_1362_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_147 ec42542_1362_1_211) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_477 p B (ec42542_1362_1_537 p B)

private theorem ec42542_1362_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_284 ec42542_1362_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_520 p B (ec42542_1362_1_524 p B)

private theorem ec42542_1362_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_246 ec42542_1362_1_280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_469 p B (ec42542_1362_1_545 p B)

private theorem ec42542_1362_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_215 ec42542_1362_1_268) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_531 p B (ec42542_1362_1_534 p B)

private theorem ec42542_1362_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_237 ec42542_1362_1_276) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_494 p B (ec42542_1362_1_550 p B)

private theorem ec42542_1362_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_263 ec42542_1362_1_265) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_544 p B (ec42542_1362_1_540 p B)

private theorem ec42542_1362_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_241 ec42542_1362_1_282) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_485 p B (ec42542_1362_1_554 p B)

private theorem ec42542_1362_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_295 ec42542_1362_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_295 ec42542_1362_1_293 Bool.false Bool.false (ec42542_1362_1_557 p B)

private theorem ec42542_1362_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_230 ec42542_1362_1_289) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_509 p B (ec42542_1362_1_556 p B)

private theorem ec42542_1362_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_308 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_299 ec42542_1362_1_308) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_299 ec42542_1362_1_308 Bool.true Bool.true (ec42542_1362_1_559 p B)

private theorem ec42542_1362_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_296 ec42542_1362_1_306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_548 p B (ec42542_1362_1_552 p B)

private theorem ec42542_1362_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_295 ec42542_1362_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_558 p B (ec42542_1362_1_553 p B)

private theorem ec42542_1362_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) ec42542_1362_1_331 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add ec42542_1362_1_311 ec42542_1362_1_331) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B ec42542_1362_1_311 ec42542_1362_1_331 Bool.false Bool.true (ec42542_1362_1_562 p B)

private theorem ec42542_1362_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_325 p B

private theorem ec42542_1362_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1362_1_314 p B) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1362_1_327 p B

private theorem ec42542_1362_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), Not (@LE.le Real Real.instLE B (ec42542_1362_1_117 p)) → @LT.lt Real Real.instLT (ec42542_1362_1_117 p) B :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (h : Not (@LE.le Real Real.instLE B (ec42542_1362_1_117 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 B (ec42542_1362_1_117 p) h

private theorem ec42542_1362_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE B (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))))) → Not (@LE.le Real Real.instLE B (ec42542_1362_1_117 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (Bhi : @LE.le Real Real.instLE B (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (h : Not (@LE.le Real Real.instLE B (ec42542_1362_1_117 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B) (Nat.add ec42542_1362_1_334 ec42542_1362_1_335) (ec42542_1362_1_564 p B ec42542_1362_1_334 ec42542_1362_1_335 Bool.true Bool.true (ec42542_1362_1_564 p B ec42542_1362_1_303 ec42542_1362_1_330 Bool.true Bool.false (ec42542_1362_1_564 p B ec42542_1362_1_277 ec42542_1362_1_290 Bool.true Bool.false (ec42542_1362_1_564 p B ec42542_1362_1_216 ec42542_1362_1_248 Bool.false Bool.true (ec42542_1362_1_565 p B ec42542_1362_1_214 Bool.false (nat_lit 12799) (ec42542_1362_1_529 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false B (ec42542_1362_1_128 p) Bhi (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1362_1_118 p) B ((ec42542_1362_1_115 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p) ec42542_1362_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1362_1_99 p) (nat_lit 0) ec42542_1362_1_38 (ec42542_1362_1_129 p) (ec42542_1362_1_261 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec42542_1362_1_177 p Bool.false Bool.false (ec42542_1362_1_148 p Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec42542_1362_1_126 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) (nat_lit 0) ec42542_1362_1_55 (ec42542_1362_1_127 p) (ec42542_1362_1_219 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1362_1_75 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1362_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec42542_1362_1_96 p)))) (ec42542_1362_1_298 p))) ((ec42542_1362_1_47 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.k p)).1)) (ec42542_1362_1_566 p B h))))) (ec42542_1362_1_551 p B)) (ec42542_1362_1_555 p B)) (ec42542_1362_1_561 p B)) (ec42542_1362_1_563 p B (ec42542_1362_1_560 p B (ec42542_1362_1_549 p B (ec42542_1362_1_504 p B (ec42542_1362_1_565 p B ec42542_1362_1_223 Bool.true (nat_lit 12799) (ec42542_1362_1_513 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec42542_1362_1_118 p) B (ec42542_1362_1_566 p B h) (ec42542_1362_1_332 p))))))))) ((by decide +kernel))

private theorem ec42542_1492_1_8 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec42542_1492_1_31 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1492_1_17 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1492_1_17 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1492_1_17 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1492_1_17 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1492_1_17 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_17 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1492_1_17 p) → @LE.le Real Real.instLE (ec42542_1492_1_17 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1492_1_17 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec42542_1492_1_17 p)

private theorem ec42542_1492_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1492_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1492_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec42542_1492_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1492_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1492_1_16 ((by decide +kernel))).2

private theorem ec42542_1492_1_46 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1492_1_17 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1492_1_17 p) ec42542_1492_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1492_1_17 p) ec42542_1492_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec42542_1492_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_17 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec42542_1492_1_17 p) → @LE.le Real Real.instLE (ec42542_1492_1_17 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec42542_1492_1_17 p) ec42542_1492_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1492_1_31 p ec42542_1492_1_15 ((by decide +kernel))).2

private theorem ec42542_1492_1_60 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec42542_1492_1_58 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec42542_1492_1_58 p))) (ec42542_1492_1_58 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec42542_1492_1_58 p)

private theorem ec42542_1492_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec42542_1492_1_59 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec42542_1492_1_59 p))) (ec42542_1492_1_59 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec42542_1492_1_59 p)

private theorem ec42542_1492_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec42542_1492_1_59 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec42542_1492_1_63 p).1

private theorem ec42542_1492_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec42542_1492_1_50 ec42542_1492_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec42542_1492_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec42542_1492_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec42542_1492_1_50 ec42542_1492_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec42542_1492_1_114 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105

private theorem ec42542_1492_1_115 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105

private theorem ec42542_1492_1_119 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105 ec42542_1492_1_18 ec42542_1492_1_105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105

private theorem ec42542_1492_1_191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105 ec42542_1492_1_3 ec42542_1492_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105 ec42542_1492_1_3 ec42542_1492_1_78 ec42542_1492_1_39 ec42542_1492_1_119

private theorem ec42542_1492_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)

private theorem ec42542_1492_1_229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_83 (ec42542_1492_1_226 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)

private theorem ec42542_1492_1_230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)

private theorem ec42542_1492_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)

private theorem ec42542_1492_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec42542_1492_1_228 p B)

private theorem ec42542_1492_1_244 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1492_1_78 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105 (Nat.add ec42542_1492_1_41 ec42542_1492_1_51) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1492_1_78 (nat_lit 0) (ec42542_1492_1_23 ec42542_1492_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec42542_1492_1_113) (ec42542_1492_1_114 ec42542_1492_1_3 ec42542_1492_1_78 ec42542_1492_1_39 ec42542_1492_1_119) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec42542_1492_1_113 ec42542_1492_1_41 ec42542_1492_1_51 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec42542_1492_1_113 ec42542_1492_1_37 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec42542_1492_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1492_1_25 (nat_lit 0) ec42542_1492_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec42542_1492_1_113) (ec42542_1492_1_115 (nat_lit 1) ec42542_1492_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec42542_1492_1_191) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec42542_1492_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec42542_1492_1_25) ec42542_1492_1_78 ec42542_1492_1_34 ec42542_1492_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec42542_1492_1_113 ec42542_1492_1_25 ec42542_1492_1_28 (nat_lit 10000000000) (ec42542_1492_1_114 (nat_lit 1) ec42542_1492_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec42542_1492_1_191)) (ec42542_1492_1_115 ec42542_1492_1_3 ec42542_1492_1_78 ec42542_1492_1_39 ec42542_1492_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec42542_1492_1_78 ec42542_1492_1_25 Bool.false (nat_lit 10000000000) (nat_lit 0) ec42542_1492_1_74)))

private theorem ec42542_1492_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_82 (ec42542_1492_1_225 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_82 (ec42542_1492_1_12 p) (ec42542_1492_1_225 p B) (ec42542_1492_1_229 p B)

private theorem ec42542_1492_1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_79 (ec42542_1492_1_223 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_79 ec42542_1492_1_81 (ec42542_1492_1_223 p B) (ec42542_1492_1_245 p B)

private theorem ec42542_1492_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_77 (ec42542_1492_1_220 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_77 (ec42542_1492_1_59 p) (ec42542_1492_1_220 p B) (ec42542_1492_1_246 p B)

private theorem ec42542_1492_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_76 (ec42542_1492_1_219 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_76 (ec42542_1492_1_71 p) (ec42542_1492_1_219 p B) (ec42542_1492_1_247 p B)

private theorem ec42542_1492_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_75 (ec42542_1492_1_217 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_75 (ec42542_1492_1_58 p) (ec42542_1492_1_217 p B) (ec42542_1492_1_248 p B)

private theorem ec42542_1492_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_73 (ec42542_1492_1_216 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_73 (ec42542_1492_1_70 p) (ec42542_1492_1_216 p B) (ec42542_1492_1_249 p B)

private theorem ec42542_1492_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (ec42542_1492_1_71 p) (ec42542_1492_1_12 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_141 ec42542_1492_1_146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_233 p B (ec42542_1492_1_71 p) (ec42542_1492_1_12 p) ec42542_1492_1_141 ec42542_1492_1_146 (ec42542_1492_1_230 p B ec42542_1492_1_76 (ec42542_1492_1_71 p) (ec42542_1492_1_219 p B) (ec42542_1492_1_247 p B)) (ec42542_1492_1_231 p B ec42542_1492_1_82 (ec42542_1492_1_12 p) (ec42542_1492_1_225 p B) (ec42542_1492_1_229 p B))

private theorem ec42542_1492_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_141 ec42542_1492_1_146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_251 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec42542_1492_1_61 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec42542_1492_1_8 p) (ec42542_1492_1_65 p))

private theorem ec42542_1492_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (ec42542_1492_1_30 p) ec42542_1492_1_131 → @LE.le Real Real.instLE (ec42542_1492_1_70 p) (ec42542_1492_1_30 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_136 ec42542_1492_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_233 p B (ec42542_1492_1_70 p) (ec42542_1492_1_30 p) ec42542_1492_1_136 ec42542_1492_1_131 (ec42542_1492_1_230 p B ec42542_1492_1_73 (ec42542_1492_1_70 p) (ec42542_1492_1_216 p B) (ec42542_1492_1_249 p B))

private theorem ec42542_1492_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_72 (ec42542_1492_1_67 p) (ec42542_1492_1_211 p B) (ec42542_1492_1_250 p B)

private theorem ec42542_1492_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_72 (ec42542_1492_1_211 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_72 (ec42542_1492_1_67 p) (ec42542_1492_1_211 p B) (ec42542_1492_1_250 p B)

private theorem ec42542_1492_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_72 (ec42542_1492_1_67 p) (ec42542_1492_1_211 p B) (ec42542_1492_1_250 p B)

private theorem ec42542_1492_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 319999)) ec42542_1492_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_187 Bool.false (nat_lit 319999) (ec42542_1492_1_252 p B)

private theorem ec42542_1492_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) ec42542_1492_1_9 ec42542_1492_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_67 p) ec42542_1492_1_9) (Nat.add ec42542_1492_1_134 ec42542_1492_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_240 p B (ec42542_1492_1_67 p) ec42542_1492_1_9 ec42542_1492_1_134 ec42542_1492_1_106 (ec42542_1492_1_256 p B)

private theorem ec42542_1492_1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1492_1_27 p)) ec42542_1492_1_126 → @Eq Real (ec42542_1492_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1492_1_27 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_133 ec42542_1492_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_232 p B (ec42542_1492_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1492_1_27 p)) ec42542_1492_1_133 ec42542_1492_1_126 (ec42542_1492_1_254 p B)

private theorem ec42542_1492_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_69 (ec42542_1492_1_209 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_69 (ec42542_1492_1_30 p) (ec42542_1492_1_209 p B) (ec42542_1492_1_255 p B)

private theorem ec42542_1492_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_30 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_69 (ec42542_1492_1_30 p) (ec42542_1492_1_209 p B) (ec42542_1492_1_255 p B)

private theorem ec42542_1492_1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_30 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_69 (ec42542_1492_1_30 p) (ec42542_1492_1_209 p B) (ec42542_1492_1_255 p B)

private theorem ec42542_1492_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_188 ec42542_1492_1_196) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_188 ec42542_1492_1_196 Bool.false Bool.true (ec42542_1492_1_257 p B)

private theorem ec42542_1492_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1492_1_30 p))) (Nat.mul (nat_lit 10000) ec42542_1492_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B (ec42542_1492_1_30 p) ec42542_1492_1_132 (nat_lit 10000) (ec42542_1492_1_262 p B)

private theorem ec42542_1492_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_62 (ec42542_1492_1_68 p) (ec42542_1492_1_207 p B) (ec42542_1492_1_260 p B)

private theorem ec42542_1492_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_62 (ec42542_1492_1_68 p) (ec42542_1492_1_207 p B) (ec42542_1492_1_260 p B)

private theorem ec42542_1492_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_62 (ec42542_1492_1_207 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_62 (ec42542_1492_1_68 p) (ec42542_1492_1_207 p B) (ec42542_1492_1_260 p B)

private theorem ec42542_1492_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1492_1_71 p) (ec42542_1492_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_143 ec42542_1492_1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B (ec42542_1492_1_59 p) (ec42542_1492_1_71 p) ec42542_1492_1_143 ec42542_1492_1_140 (ec42542_1492_1_230 p B ec42542_1492_1_77 (ec42542_1492_1_59 p) (ec42542_1492_1_220 p B) (ec42542_1492_1_246 p B)) (ec42542_1492_1_231 p B ec42542_1492_1_76 (ec42542_1492_1_71 p) (ec42542_1492_1_219 p B) (ec42542_1492_1_247 p B))

private theorem ec42542_1492_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_143 ec42542_1492_1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_268 p B (ec42542_1492_1_63 p).2

private theorem ec42542_1492_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (ec42542_1492_1_68 p) ec42542_1492_1_127 → @Eq Real (ec42542_1492_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1492_1_30 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_135 ec42542_1492_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1492_1_30 p)) (ec42542_1492_1_68 p) ec42542_1492_1_135 ec42542_1492_1_127 (ec42542_1492_1_264 p B)

private theorem ec42542_1492_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_68 p))) (Nat.mul (nat_lit 65536) ec42542_1492_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B (ec42542_1492_1_68 p) ec42542_1492_1_128 (nat_lit 65536) (ec42542_1492_1_265 p B)

private theorem ec42542_1492_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_54 (ec42542_1492_1_203 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_54 (ec42542_1492_1_27 p) (ec42542_1492_1_203 p B) (ec42542_1492_1_267 p B)

private theorem ec42542_1492_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_27 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_54 (ec42542_1492_1_27 p) (ec42542_1492_1_203 p B) (ec42542_1492_1_267 p B)

private theorem ec42542_1492_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_27 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_54 (ec42542_1492_1_27 p) (ec42542_1492_1_203 p B) (ec42542_1492_1_267 p B)

private theorem ec42542_1492_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 319999)) ec42542_1492_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_184 Bool.false (nat_lit 319999) (ec42542_1492_1_269 p B)

private theorem ec42542_1492_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_59 p) ec42542_1492_1_33) ec42542_1492_1_166 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_59 p) ec42542_1492_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_130 ec42542_1492_1_166) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_234 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_59 p) ec42542_1492_1_33) ec42542_1492_1_130 ec42542_1492_1_166 (ec42542_1492_1_271 p B)

private theorem ec42542_1492_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1492_1_27 p))) (Nat.mul (nat_lit 300) ec42542_1492_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B (ec42542_1492_1_27 p) ec42542_1492_1_123 (nat_lit 300) (ec42542_1492_1_274 p B)

private theorem ec42542_1492_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1492_1_27 p)) (Nat.mul (nat_lit 214) ec42542_1492_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_237 p B (ec42542_1492_1_27 p) ec42542_1492_1_124 (nat_lit 214) (ec42542_1492_1_273 p B)

private theorem ec42542_1492_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_49 (ec42542_1492_1_200 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_49 (ec42542_1492_1_66 p) (ec42542_1492_1_200 p B) (ec42542_1492_1_272 p B)

private theorem ec42542_1492_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_49 (ec42542_1492_1_66 p) (ec42542_1492_1_200 p B) (ec42542_1492_1_272 p B)

private theorem ec42542_1492_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_49 (ec42542_1492_1_66 p) (ec42542_1492_1_200 p B) (ec42542_1492_1_272 p B)

private theorem ec42542_1492_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (ec42542_1492_1_66 p) ec42542_1492_1_121 → @Eq Real (ec42542_1492_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1492_1_27 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_129 ec42542_1492_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1492_1_27 p)) (ec42542_1492_1_66 p) ec42542_1492_1_129 ec42542_1492_1_121 (ec42542_1492_1_277 p B)

private theorem ec42542_1492_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_66 p))) (Nat.mul (nat_lit 65536) ec42542_1492_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B (ec42542_1492_1_66 p) ec42542_1492_1_122 (nat_lit 65536) (ec42542_1492_1_280 p B)

private theorem ec42542_1492_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_56 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_48 (ec42542_1492_1_56 p) (ec42542_1492_1_194 p B) (ec42542_1492_1_279 p B)

private theorem ec42542_1492_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_48 (ec42542_1492_1_56 p) (ec42542_1492_1_194 p B) (ec42542_1492_1_279 p B)

private theorem ec42542_1492_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_48 (ec42542_1492_1_194 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_48 (ec42542_1492_1_56 p) (ec42542_1492_1_194 p B) (ec42542_1492_1_279 p B)

private theorem ec42542_1492_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_58 p) ec42542_1492_1_33) ec42542_1492_1_163 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_58 p) ec42542_1492_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_125 ec42542_1492_1_163) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_234 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_58 p) ec42542_1492_1_33) ec42542_1492_1_125 ec42542_1492_1_163 (ec42542_1492_1_283 p B)

private theorem ec42542_1492_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (ec42542_1492_1_5 B) ec42542_1492_1_94 → @LT.lt Real Real.instLT (ec42542_1492_1_56 p) (ec42542_1492_1_5 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_116 ec42542_1492_1_94) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_234 p B (ec42542_1492_1_56 p) (ec42542_1492_1_5 B) ec42542_1492_1_116 ec42542_1492_1_94 (ec42542_1492_1_284 p B)

private theorem ec42542_1492_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) ec42542_1492_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_45 ec42542_1492_1_11 (ec42542_1492_1_186 p B) (ec42542_1492_1_286 p B)

private theorem ec42542_1492_1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1492_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_45 ec42542_1492_1_11 (ec42542_1492_1_186 p B) (ec42542_1492_1_286 p B)

private theorem ec42542_1492_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_45 (ec42542_1492_1_186 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_45 ec42542_1492_1_11 (ec42542_1492_1_186 p B) (ec42542_1492_1_286 p B)

private theorem ec42542_1492_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1492_1_11) (Nat.mul (nat_lit 256) ec42542_1492_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_237 p B ec42542_1492_1_11 ec42542_1492_1_111 (nat_lit 256) (ec42542_1492_1_289 p B)

private theorem ec42542_1492_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1492_1_11)) (Nat.mul (nat_lit 10) ec42542_1492_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B ec42542_1492_1_11 ec42542_1492_1_112 (nat_lit 10) (ec42542_1492_1_290 p B)

private theorem ec42542_1492_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1492_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_44 ec42542_1492_1_13 (ec42542_1492_1_174 p B) (ec42542_1492_1_291 p B)

private theorem ec42542_1492_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_44 (ec42542_1492_1_174 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_44 ec42542_1492_1_13 (ec42542_1492_1_174 p B) (ec42542_1492_1_291 p B)

private theorem ec42542_1492_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) ec42542_1492_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_44 ec42542_1492_1_13 (ec42542_1492_1_174 p B) (ec42542_1492_1_291 p B)

private theorem ec42542_1492_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1492_1_70 p) (ec42542_1492_1_58 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_139 ec42542_1492_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B (ec42542_1492_1_58 p) (ec42542_1492_1_70 p) ec42542_1492_1_139 ec42542_1492_1_137 (ec42542_1492_1_230 p B ec42542_1492_1_75 (ec42542_1492_1_58 p) (ec42542_1492_1_217 p B) (ec42542_1492_1_248 p B)) (ec42542_1492_1_231 p B ec42542_1492_1_73 (ec42542_1492_1_70 p) (ec42542_1492_1_216 p B) (ec42542_1492_1_249 p B))

private theorem ec42542_1492_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_139 ec42542_1492_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_297 p B (ec42542_1492_1_60 p).2

private theorem ec42542_1492_1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) ec42542_1492_1_13 ec42542_1492_1_109 → @Eq Real ec42542_1492_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1492_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_120 ec42542_1492_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1492_1_11) ec42542_1492_1_13 ec42542_1492_1_120 ec42542_1492_1_109 (ec42542_1492_1_293 p B)

private theorem ec42542_1492_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE ec42542_1492_1_81 (ec42542_1492_1_27 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_144 ec42542_1492_1_124) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_233 p B ec42542_1492_1_81 (ec42542_1492_1_27 p) ec42542_1492_1_144 ec42542_1492_1_124 (ec42542_1492_1_230 p B ec42542_1492_1_79 ec42542_1492_1_81 (ec42542_1492_1_223 p B) (ec42542_1492_1_245 p B)) (ec42542_1492_1_273 p B)

private theorem ec42542_1492_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1492_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_38 ec42542_1492_1_9 (ec42542_1492_1_164 p B) (ec42542_1492_1_295 p B)

private theorem ec42542_1492_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) ec42542_1492_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_38 ec42542_1492_1_9 (ec42542_1492_1_164 p B) (ec42542_1492_1_295 p B)

private theorem ec42542_1492_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_38 (ec42542_1492_1_164 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_38 ec42542_1492_1_9 (ec42542_1492_1_164 p B) (ec42542_1492_1_295 p B)

private theorem ec42542_1492_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 209715199999999)) ec42542_1492_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_180 Bool.false (nat_lit 209715199999999) (ec42542_1492_1_298 p B)

private theorem ec42542_1492_1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1492_1_9)) (Nat.mul (nat_lit 10) ec42542_1492_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B ec42542_1492_1_9 ec42542_1492_1_107 (nat_lit 10) (ec42542_1492_1_301 p B)

private theorem ec42542_1492_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) ec42542_1492_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_35 ec42542_1492_1_10 (ec42542_1492_1_155 p B) (ec42542_1492_1_303 p B)

private theorem ec42542_1492_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1492_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_35 ec42542_1492_1_10 (ec42542_1492_1_155 p B) (ec42542_1492_1_303 p B)

private theorem ec42542_1492_1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_35 (ec42542_1492_1_155 p B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_35 ec42542_1492_1_10 (ec42542_1492_1_155 p B) (ec42542_1492_1_303 p B)

private theorem ec42542_1492_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1492_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec42542_1492_1_12 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_148 ec42542_1492_1_118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec42542_1492_1_12 p)) (ec42542_1492_1_56 p) ec42542_1492_1_148 ec42542_1492_1_118 (ec42542_1492_1_236 p B (ec42542_1492_1_12 p) ec42542_1492_1_147 (nat_lit 100) (ec42542_1492_1_230 p B ec42542_1492_1_82 (ec42542_1492_1_12 p) (ec42542_1492_1_225 p B) (ec42542_1492_1_229 p B))) (ec42542_1492_1_285 p B)

private theorem ec42542_1492_1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_148 ec42542_1492_1_118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_309 p B (ec42542_1492_1_43 p).2.1

private theorem ec42542_1492_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_144 ec42542_1492_1_124) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_300 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec42542_1492_1_78 (ec42542_1492_1_17 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec42542_1492_1_244)

private theorem ec42542_1492_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_183 ec42542_1492_1_185) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_183 ec42542_1492_1_185 Bool.false Bool.false (ec42542_1492_1_304 p B)

private theorem ec42542_1492_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1492_1_13) ec42542_1492_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1492_1_24 ec42542_1492_1_13)) (Nat.add ec42542_1492_1_108 ec42542_1492_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec42542_1492_1_228 p B) ec42542_1492_1_24 ec42542_1492_1_13 ec42542_1492_1_108 ec42542_1492_1_110 (ec42542_1492_1_305 p B)

private theorem ec42542_1492_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_29 (ec42542_1492_1_102 p) (ec42542_1492_1_96 B) (ec42542_1492_1_308 p B)

private theorem ec42542_1492_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_29 (ec42542_1492_1_96 B) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_29 (ec42542_1492_1_102 p) (ec42542_1492_1_96 B) (ec42542_1492_1_308 p B)

private theorem ec42542_1492_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_29 (ec42542_1492_1_102 p) (ec42542_1492_1_96 B) (ec42542_1492_1_308 p B)

private theorem ec42542_1492_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) ec42542_1492_1_81 ec42542_1492_1_145 → @Eq Real ec42542_1492_1_81 ec42542_1492_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_104 ec42542_1492_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B ec42542_1492_1_10 ec42542_1492_1_81 ec42542_1492_1_104 ec42542_1492_1_145 (ec42542_1492_1_307 p B)

private theorem ec42542_1492_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 3199)) ec42542_1492_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_179 Bool.false (nat_lit 3199) (ec42542_1492_1_310 p B)

private theorem ec42542_1492_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 4123168604159999315199)) ec42542_1492_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_178 Bool.false (nat_lit 4123168604159999315199) (ec42542_1492_1_311 p B)

private theorem ec42542_1492_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_22 ec42542_1492_1_80 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_22 (ec42542_1492_1_5 B) ec42542_1492_1_80 (ec42542_1492_1_315 p B)

private theorem ec42542_1492_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (ec42542_1492_1_5 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_22) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_22 (ec42542_1492_1_5 B) ec42542_1492_1_80 (ec42542_1492_1_315 p B)

private theorem ec42542_1492_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec42542_1492_1_5 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_22) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_22 (ec42542_1492_1_5 B) ec42542_1492_1_80 (ec42542_1492_1_315 p B)

private theorem ec42542_1492_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_67 p) ec42542_1492_1_9) ec42542_1492_1_165 → @Eq Real (ec42542_1492_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_67 p) ec42542_1492_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_101 ec42542_1492_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_232 p B (ec42542_1492_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_67 p) ec42542_1492_1_9) ec42542_1492_1_101 ec42542_1492_1_165 (ec42542_1492_1_316 p B)

private theorem ec42542_1492_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (ec42542_1492_1_70 p) (ec42542_1492_1_30 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_136 ec42542_1492_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_253 p B (ec42542_1492_1_261 p B)

private theorem ec42542_1492_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_136 ec42542_1492_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_324 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec42542_1492_1_64 p) (ec42542_1492_1_19 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec42542_1492_1_60 p).1)

private theorem ec42542_1492_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_182 ec42542_1492_1_168) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_182 ec42542_1492_1_168 Bool.false Bool.false (ec42542_1492_1_318 p B)

private theorem ec42542_1492_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) ec42542_1492_1_2 ec42542_1492_1_40 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_227 p B ec42542_1492_1_2 ec42542_1492_1_55 ec42542_1492_1_40 (ec42542_1492_1_320 p B)

private theorem ec42542_1492_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) ec42542_1492_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 ec42542_1492_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B ec42542_1492_1_2 ec42542_1492_1_55 ec42542_1492_1_40 (ec42542_1492_1_320 p B)

private theorem ec42542_1492_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1492_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 ec42542_1492_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B ec42542_1492_1_2 ec42542_1492_1_55 ec42542_1492_1_40 (ec42542_1492_1_320 p B)

private theorem ec42542_1492_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (ec42542_1492_1_102 p) ec42542_1492_1_100 → @LE.le Real Real.instLE (ec42542_1492_1_5 B) (ec42542_1492_1_102 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_97 ec42542_1492_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_233 p B (ec42542_1492_1_5 B) (ec42542_1492_1_102 p) ec42542_1492_1_97 ec42542_1492_1_100 (ec42542_1492_1_322 p B)

private theorem ec42542_1492_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 209715199999999)) ec42542_1492_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_176 Bool.false (nat_lit 209715199999999) (ec42542_1492_1_325 p B)

private theorem ec42542_1492_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec42542_1492_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_230 p B (nat_lit 1) ec42542_1492_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1321337242203014873242468)) (ec42542_1492_1_327 p B)

private theorem ec42542_1492_1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)) ec42542_1492_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_231 p B (nat_lit 1) ec42542_1492_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1321337242203014873242468)) (ec42542_1492_1_327 p B)

private theorem ec42542_1492_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1492_1_55)) (Nat.mul (nat_lit 594) ec42542_1492_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B ec42542_1492_1_55 ec42542_1492_1_91 (nat_lit 594) (ec42542_1492_1_329 p B)

private theorem ec42542_1492_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1492_1_55) (Nat.mul (nat_lit 100) ec42542_1492_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_237 p B ec42542_1492_1_55 ec42542_1492_1_89 (nat_lit 100) (ec42542_1492_1_328 p B)

private theorem ec42542_1492_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) ec42542_1492_1_9 ec42542_1492_1_106 → @Eq Real ec42542_1492_1_9 ec42542_1492_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_91 ec42542_1492_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B ec42542_1492_1_55 ec42542_1492_1_9 ec42542_1492_1_91 ec42542_1492_1_106 (ec42542_1492_1_329 p B)

private theorem ec42542_1492_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1492_1_25)) (Nat.mul (nat_lit 69) ec42542_1492_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_236 p B ec42542_1492_1_25 ec42542_1492_1_86 (nat_lit 69) (ec42542_1492_1_332 p B)

private theorem ec42542_1492_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec42542_1492_1_25) (Nat.mul (nat_lit 1048576) ec42542_1492_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_237 p B ec42542_1492_1_25 ec42542_1492_1_87 (nat_lit 1048576) (ec42542_1492_1_333 p B)

private theorem ec42542_1492_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1492_1_11) ec42542_1492_1_117 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1492_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1492_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_95 ec42542_1492_1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_233 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1492_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1492_1_11) ec42542_1492_1_95 ec42542_1492_1_117 (ec42542_1492_1_334 p B)

private theorem ec42542_1492_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_210 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_177 ec42542_1492_1_210) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_177 ec42542_1492_1_210 Bool.false Bool.true (ec42542_1492_1_331 p B)

private theorem ec42542_1492_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1492_1_81 ec42542_1492_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_104 ec42542_1492_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_317 p B (ec42542_1492_1_231 p B ec42542_1492_1_79 ec42542_1492_1_81 (ec42542_1492_1_223 p B) (ec42542_1492_1_245 p B))

private theorem ec42542_1492_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_104 ec42542_1492_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_341 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec42542_1492_1_78 Bool.false (nat_lit 10000000000) (nat_lit 1) ec42542_1492_1_74)

private theorem ec42542_1492_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1492_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add (nat_lit 0) ec42542_1492_1_87) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_234 p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1492_1_25 (nat_lit 0) ec42542_1492_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec42542_1492_1_228 p B)) (ec42542_1492_1_333 p B)

private theorem ec42542_1492_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add (nat_lit 0) ec42542_1492_1_87) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_343 p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec42542_1492_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1492_1_55) ec42542_1492_1_93 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1492_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1492_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_92 ec42542_1492_1_93) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_234 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1492_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1492_1_55) ec42542_1492_1_92 ec42542_1492_1_93 (ec42542_1492_1_337 p B)

private theorem ec42542_1492_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 4123168604159999315199)) ec42542_1492_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_169 Bool.false (nat_lit 4123168604159999315199) (ec42542_1492_1_342 p B)

private theorem ec42542_1492_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 94242534640509239988916)) ec42542_1492_1_90) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_90 Bool.true (nat_lit 94242534640509239988916) (ec42542_1492_1_344 p B)

private theorem ec42542_1492_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1492_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec42542_1492_1_27 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_133 ec42542_1492_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_259 p B (ec42542_1492_1_278 p B)

private theorem ec42542_1492_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_133 ec42542_1492_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_348 p B (ec42542_1492_1_46 p).2.1

private theorem ec42542_1492_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1492_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec42542_1492_1_30 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_135 ec42542_1492_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_270 p B (ec42542_1492_1_266 p B)

private theorem ec42542_1492_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_135 ec42542_1492_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_350 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec42542_1492_1_19 p) ec42542_1492_1_21 ((by decide +kernel))).2.2.1

private theorem ec42542_1492_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 3199)) ec42542_1492_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_171 Bool.false (nat_lit 3199) (ec42542_1492_1_349 p B)

private theorem ec42542_1492_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 20971519999)) ec42542_1492_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_172 Bool.false (nat_lit 20971519999) (ec42542_1492_1_351 p B)

private theorem ec42542_1492_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_173 ec42542_1492_1_170) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_173 ec42542_1492_1_170 Bool.false Bool.false (ec42542_1492_1_352 p B)

private theorem ec42542_1492_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_175 ec42542_1492_1_205) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_175 ec42542_1492_1_205 Bool.false Bool.false (ec42542_1492_1_353 p B)

private theorem ec42542_1492_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_59 p) ec42542_1492_1_33) (Nat.add ec42542_1492_1_142 ec42542_1492_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_240 p B (ec42542_1492_1_59 p) ec42542_1492_1_33 ec42542_1492_1_142 ec42542_1492_1_88 (ec42542_1492_1_231 p B ec42542_1492_1_77 (ec42542_1492_1_59 p) (ec42542_1492_1_220 p B) (ec42542_1492_1_246 p B)) (ec42542_1492_1_338 p B)

private theorem ec42542_1492_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_67 p) ec42542_1492_1_9) (Nat.add ec42542_1492_1_134 ec42542_1492_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_258 p B (ec42542_1492_1_302 p B)

private theorem ec42542_1492_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1492_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec42542_1492_1_27 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_129 ec42542_1492_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_282 p B (ec42542_1492_1_281 p B)

private theorem ec42542_1492_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_129 ec42542_1492_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_358 p B (ec42542_1492_1_31 p ec42542_1492_1_20 ((by decide +kernel))).2.2.1

private theorem ec42542_1492_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 13743895347199999999)) ec42542_1492_1_167) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_167 Bool.false (nat_lit 13743895347199999999) (ec42542_1492_1_359 p B)

private theorem ec42542_1492_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_58 p) ec42542_1492_1_33) (Nat.add ec42542_1492_1_138 ec42542_1492_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_240 p B (ec42542_1492_1_58 p) ec42542_1492_1_33 ec42542_1492_1_138 ec42542_1492_1_88 (ec42542_1492_1_231 p B ec42542_1492_1_75 (ec42542_1492_1_58 p) (ec42542_1492_1_217 p B) (ec42542_1492_1_248 p B)) (ec42542_1492_1_338 p B)

private theorem ec42542_1492_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_183 ec42542_1492_1_185) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_312 p B (ec42542_1492_1_275 p B)

private theorem ec42542_1492_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1492_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1492_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_120 ec42542_1492_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_299 p B (ec42542_1492_1_296 p B)

private theorem ec42542_1492_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_120 ec42542_1492_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_363 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec42542_1492_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 4123168604159999315199)) ec42542_1492_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_161 Bool.false (nat_lit 4123168604159999315199) (ec42542_1492_1_364 p B)

private theorem ec42542_1492_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (ec42542_1492_1_56 p) (ec42542_1492_1_5 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_116 ec42542_1492_1_94) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_288 p B (ec42542_1492_1_321 p B)

private theorem ec42542_1492_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1492_1_24 ec42542_1492_1_13)) (Nat.add ec42542_1492_1_108 ec42542_1492_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_313 p B (ec42542_1492_1_294 p B)

private theorem ec42542_1492_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_162 ec42542_1492_1_202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_162 ec42542_1492_1_202 Bool.false Bool.false (ec42542_1492_1_365 p B)

private theorem ec42542_1492_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec42542_1492_1_228 p B) ec42542_1492_1_10 ec42542_1492_1_103 → @Eq Real ec42542_1492_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1492_1_24 ec42542_1492_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_160 ec42542_1492_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_235 p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1492_1_24 ec42542_1492_1_13) ec42542_1492_1_10 ec42542_1492_1_160 ec42542_1492_1_103 (ec42542_1492_1_367 p B)

private theorem ec42542_1492_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec42542_1492_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec42542_1492_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_95 ec42542_1492_1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_339 p B (ec42542_1492_1_292 p B)

private theorem ec42542_1492_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_95 ec42542_1492_1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_370 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec42542_1492_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1492_1_9 ec42542_1492_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_91 ec42542_1492_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_336 p B (ec42542_1492_1_302 p B)

private theorem ec42542_1492_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_91 ec42542_1492_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_372 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec42542_1492_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 161061273599999973249)) ec42542_1492_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_156 Bool.false (nat_lit 161061273599999973249) (ec42542_1492_1_371 p B)

private theorem ec42542_1492_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 41231686041599993148799)) ec42542_1492_1_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_152 Bool.false (nat_lit 41231686041599993148799) (ec42542_1492_1_373 p B)

private theorem ec42542_1492_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE (ec42542_1492_1_5 B) (ec42542_1492_1_102 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_97 ec42542_1492_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_330 p B (ec42542_1492_1_314 p B)

private theorem ec42542_1492_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_158 ec42542_1492_1_181) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_158 ec42542_1492_1_181 Bool.false Bool.false (ec42542_1492_1_374 p B)

private theorem ec42542_1492_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_59 p) ec42542_1492_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_130 ec42542_1492_1_166) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_276 p B (ec42542_1492_1_356 p B)

private theorem ec42542_1492_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_130 ec42542_1492_1_166) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_378 p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec42542_1492_1_59 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec42542_1492_1_19 p) ec42542_1492_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec42542_1492_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 319999)) ec42542_1492_1_197) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_197 Bool.true (nat_lit 319999) (ec42542_1492_1_379 p B)

private theorem ec42542_1492_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_199 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_198 ec42542_1492_1_199) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_198 ec42542_1492_1_199 Bool.true Bool.true (ec42542_1492_1_380 p B)

private theorem ec42542_1492_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec42542_1492_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec42542_1492_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_92 ec42542_1492_1_93) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_345 p B (ec42542_1492_1_335 p B)

private theorem ec42542_1492_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_92 ec42542_1492_1_93) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_382 p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec42542_1492_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 1369020825599999772592)) ec42542_1492_1_149) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_149 Bool.true (nat_lit 1369020825599999772592) (ec42542_1492_1_383 p B)

private theorem ec42542_1492_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec42542_1492_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_58 p) ec42542_1492_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_125 ec42542_1492_1_163) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_287 p B (ec42542_1492_1_361 p B)

private theorem ec42542_1492_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_125 ec42542_1492_1_163) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_385 p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec42542_1492_1_58 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec42542_1492_1_17 p) ec42542_1492_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec42542_1492_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_208 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_150 ec42542_1492_1_208) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_150 ec42542_1492_1_208 Bool.true Bool.false (ec42542_1492_1_384 p B)

private theorem ec42542_1492_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 209715199999999)) ec42542_1492_1_195) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_195 Bool.true (nat_lit 209715199999999) (ec42542_1492_1_386 p B)

private theorem ec42542_1492_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real (ec42542_1492_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec42542_1492_1_67 p) ec42542_1492_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_101 ec42542_1492_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_323 p B (ec42542_1492_1_357 p B)

private theorem ec42542_1492_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_101 ec42542_1492_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_389 p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec42542_1492_1_99 p) (ec42542_1492_1_57 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec42542_1492_1_52 (ec42542_1492_1_57 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec42542_1492_1_46 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec42542_1492_1_78 (ec42542_1492_1_17 p) ec42542_1492_1_244 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1)))

private theorem ec42542_1492_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_182 ec42542_1492_1_168) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_326 p B (ec42542_1492_1_360 p B)

private theorem ec42542_1492_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_173 ec42542_1492_1_170) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_354 p B (ec42542_1492_1_346 p B)

private theorem ec42542_1492_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 3199)) ec42542_1492_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_192 Bool.false (nat_lit 3199) (ec42542_1492_1_390 p B)

private theorem ec42542_1492_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_206 ec42542_1492_1_215) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_206 ec42542_1492_1_215 Bool.false Bool.false (ec42542_1492_1_391 p B)

private theorem ec42542_1492_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_98 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_193 ec42542_1492_1_98) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_193 ec42542_1492_1_98 Bool.false Bool.true (ec42542_1492_1_393 p B)

private theorem ec42542_1492_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @Eq Real ec42542_1492_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec42542_1492_1_24 ec42542_1492_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_160 ec42542_1492_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_369 p B (ec42542_1492_1_306 p B)

private theorem ec42542_1492_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_160 ec42542_1492_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_396 p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec42542_1492_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ (nat_lit 4123168604159999315199)) ec42542_1492_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B ec42542_1492_1_189 Bool.false (nat_lit 4123168604159999315199) (ec42542_1492_1_397 p B)

private theorem ec42542_1492_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_190 ec42542_1492_1_154) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_190 ec42542_1492_1_154 Bool.false Bool.false (ec42542_1492_1_398 p B)

private theorem ec42542_1492_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_188 ec42542_1492_1_196) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_263 p B (ec42542_1492_1_388 p B)

private theorem ec42542_1492_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_158 ec42542_1492_1_181) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_377 p B (ec42542_1492_1_319 p B)

private theorem ec42542_1492_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_193 ec42542_1492_1_98) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_395 p B (ec42542_1492_1_347 p B)

private theorem ec42542_1492_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_175 ec42542_1492_1_205) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_355 p B (ec42542_1492_1_392 p B)

private theorem ec42542_1492_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_213 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_201 ec42542_1492_1_213) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_201 ec42542_1492_1_213 Bool.true Bool.true (ec42542_1492_1_402 p B)

private theorem ec42542_1492_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_150 ec42542_1492_1_208) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_387 p B (ec42542_1492_1_362 p B)

private theorem ec42542_1492_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_177 ec42542_1492_1_210) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_340 p B (ec42542_1492_1_400 p B)

private theorem ec42542_1492_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_214 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_218 ec42542_1492_1_214) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_218 ec42542_1492_1_214 Bool.true Bool.true (ec42542_1492_1_406 p B)

private theorem ec42542_1492_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_162 ec42542_1492_1_202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_368 p B (ec42542_1492_1_401 p B)

private theorem ec42542_1492_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_190 ec42542_1492_1_154) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_399 p B (ec42542_1492_1_375 p B)

private theorem ec42542_1492_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_204 ec42542_1492_1_212) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_204 ec42542_1492_1_212 Bool.false Bool.false (ec42542_1492_1_409 p B)

private theorem ec42542_1492_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_206 ec42542_1492_1_215) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_394 p B (ec42542_1492_1_403 p B)

private theorem ec42542_1492_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_201 ec42542_1492_1_213) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_404 p B (ec42542_1492_1_405 p B)

private theorem ec42542_1492_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_221 ec42542_1492_1_224) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_221 ec42542_1492_1_224 Bool.true Bool.false (ec42542_1492_1_412 p B)

private theorem ec42542_1492_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_204 ec42542_1492_1_212) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_410 p B (ec42542_1492_1_408 p B)

private theorem ec42542_1492_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_241 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_222 ec42542_1492_1_241) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_222 ec42542_1492_1_241 Bool.false Bool.true (ec42542_1492_1_414 p B)

private theorem ec42542_1492_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_221 ec42542_1492_1_224) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_413 p B (ec42542_1492_1_411 p B)

private theorem ec42542_1492_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) ec42542_1492_1_243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.add ec42542_1492_1_242 ec42542_1492_1_243) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_238 p B ec42542_1492_1_242 ec42542_1492_1_243 Bool.true Bool.true (ec42542_1492_1_416 p B)

private theorem ec42542_1492_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec42542_1492_1_228 p B) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ ec42542_1492_1_239 p B

private theorem ec42542_1492_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), Not (@LE.le Real Real.instLE B (ec42542_1492_1_53 p)) → @LT.lt Real Real.instLT (ec42542_1492_1_53 p) B :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (h : Not (@LE.le Real Real.instLE B (ec42542_1492_1_53 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 B (ec42542_1492_1_53 p) h

private theorem ec42542_1492_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real), @LE.le Real Real.instLE B (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))))) → Not (@LE.le Real Real.instLE B (ec42542_1492_1_53 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) (Bhi : @LE.le Real Real.instLE B (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (h : Not (@LE.le Real Real.instLE B (ec42542_1492_1_53 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B) (Nat.add ec42542_1492_1_242 ec42542_1492_1_243) (ec42542_1492_1_417 p B (ec42542_1492_1_415 p B (ec42542_1492_1_407 p B (ec42542_1492_1_381 p B (ec42542_1492_1_238 p B ec42542_1492_1_153 ec42542_1492_1_159 Bool.false Bool.true (ec42542_1492_1_418 p B ec42542_1492_1_151 Bool.false (nat_lit 3199) (ec42542_1492_1_376 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false B (ec42542_1492_1_99 p) Bhi (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1492_1_53 p) B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1492_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 50))).1 (ec42542_1492_1_419 p B h))))) (ec42542_1492_1_418 p B ec42542_1492_1_157 Bool.true (nat_lit 3199) (ec42542_1492_1_366 p B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec42542_1492_1_53 p) B (ec42542_1492_1_419 p B h) ((ec42542_1492_1_43 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec42542_1492_1_61 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec42542_1492_1_65 p) (ec42542_1492_1_8 p))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Put the scales on the grid. -/
theorem plan (p : Params) : Nonempty (Plan p) := by
  obtain ⟨B, gB, Blo, Bhi⟩ := ABC.Assembly.exists_grid_scale
    (u := 512 * (p.s : ℝ) ^ 196) (x := (p.s : ℝ) ^ 214)
    p.one_le_s (by have := p.s_pos; positivity) (by 
                                                      exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec42542_1180_1_101 p) (ec42542_1180_1_56 p)) (ec42542_1180_1_223 p)))
  have hB : 0 < B := (pow_pos p.s_pos _).trans_le Blo
  obtain ⟨F, gF, Flo, Fhi⟩ := ABC.Assembly.exists_grid_scale (x := 10 * p.H / p.k)
    p.one_le_s hB (by 
                        exact (@Classical.byContradiction (@LE.le Real Real.instLE B (ec42542_1362_1_117 p)) (ec42542_1362_1_567 p B Bhi)))
  obtain ⟨L, gL, Llo, Lhi⟩ := ABC.Assembly.exists_grid_scale (x := p.X ^ 100)
    p.one_le_s hB (by 
                        exact (@Classical.byContradiction (@LE.le Real Real.instLE B (ec42542_1492_1_53 p)) (ec42542_1492_1_420 p B Bhi)))
  exact ⟨⟨_, B, F, L, gB, gF, gL, rfl, Blo, Bhi, Flo, Fhi, Llo, Lhi⟩⟩

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SimultaneousTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

private theorem ec68313_865_1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec68313_865_1_8 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec68313_865_1_24 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2.2.2.2.2

private theorem ec68313_865_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec68313_865_1_22)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec68313_865_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec68313_865_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec68313_865_1_22) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec68313_865_1_8 p ec68313_865_1_22 ((by decide +kernel))).2

private theorem ec68313_865_1_44 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec68313_865_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec68313_865_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec68313_865_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec68313_865_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec68313_865_1_8 p ec68313_865_1_17 ((by decide +kernel))).2

private theorem ec68313_865_1_61 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec68313_865_1_59 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec68313_865_1_59 p))) (ec68313_865_1_59 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec68313_865_1_59 p)

private theorem ec68313_865_1_62 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec68313_865_1_60 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec68313_865_1_60 p))) (ec68313_865_1_60 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec68313_865_1_60 p)

private theorem ec68313_865_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec68313_865_1_60 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec68313_865_1_62 p).1

private theorem ec68313_865_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec68313_865_1_50 ec68313_865_1_15) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec68313_865_1_15) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec68313_865_1_15) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec68313_865_1_50 ec68313_865_1_15 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec68313_865_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec68313_865_1_63 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec68313_865_1_66 p) (ec68313_865_1_7 p)

private theorem ec68313_865_1_112 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103

private theorem ec68313_865_1_113 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103 ec68313_865_1_23 ec68313_865_1_103 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103

private theorem ec68313_865_1_114 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103

private theorem ec68313_865_1_129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec68313_865_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec68313_865_1_44 p).1 (ec68313_865_1_107 p)

private theorem ec68313_865_1_190 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103 ec68313_865_1_2 ec68313_865_1_40 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103 ec68313_865_1_2 ec68313_865_1_78 ec68313_865_1_40 ec68313_865_1_113

private theorem ec68313_865_1_230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_82 (ec68313_865_1_229 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)

private theorem ec68313_865_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)

private theorem ec68313_865_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)

private theorem ec68313_865_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412917888188442256524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412917888188442256524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412917888188442256524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)

private theorem ec68313_865_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec68313_865_1_231 p r)

private theorem ec68313_865_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_81 (ec68313_865_1_228 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_81 (ec68313_865_1_20 p r) (ec68313_865_1_228 p) (ec68313_865_1_230 p r)

private theorem ec68313_865_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_79 (ec68313_865_1_225 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_79 (ec68313_865_1_33 p) (ec68313_865_1_225 p) (ec68313_865_1_247 p r)

private theorem ec68313_865_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_77 (ec68313_865_1_224 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_77 (ec68313_865_1_67 p) (ec68313_865_1_224 p) (ec68313_865_1_248 p r)

private theorem ec68313_865_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_76 (ec68313_865_1_223 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_76 (ec68313_865_1_68 p) (ec68313_865_1_223 p) (ec68313_865_1_249 p r)

private theorem ec68313_865_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_75 (ec68313_865_1_221 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_75 (ec68313_865_1_57 p) (ec68313_865_1_221 p) (ec68313_865_1_250 p r)

private theorem ec68313_865_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_73 (ec68313_865_1_219 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_73 (ec68313_865_1_56 p) (ec68313_865_1_219 p) (ec68313_865_1_251 p r)

private theorem ec68313_865_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) ec68313_865_1_12 ec68313_865_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_56 p) ec68313_865_1_12) (Nat.add ec68313_865_1_136 ec68313_865_1_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_235 p r (ec68313_865_1_56 p) ec68313_865_1_12 ec68313_865_1_136 ec68313_865_1_119 (ec68313_865_1_232 p r ec68313_865_1_73 (ec68313_865_1_56 p) (ec68313_865_1_219 p) (ec68313_865_1_251 p r))

private theorem ec68313_865_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec68313_865_1_9 p)) ec68313_865_1_131 → @Eq Real (ec68313_865_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec68313_865_1_9 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_135 ec68313_865_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_238 p r (ec68313_865_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec68313_865_1_9 p)) ec68313_865_1_135 ec68313_865_1_131 (ec68313_865_1_234 p r ec68313_865_1_73 (ec68313_865_1_56 p) (ec68313_865_1_219 p) (ec68313_865_1_251 p r))

private theorem ec68313_865_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (ec68313_865_1_32 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_72 (ec68313_865_1_32 p) (ec68313_865_1_215 p) (ec68313_865_1_252 p r)

private theorem ec68313_865_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec68313_865_1_32 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_72 (ec68313_865_1_32 p) (ec68313_865_1_215 p) (ec68313_865_1_252 p r)

private theorem ec68313_865_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_72 (ec68313_865_1_215 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_72 (ec68313_865_1_32 p) (ec68313_865_1_215 p) (ec68313_865_1_252 p r)

private theorem ec68313_865_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec68313_865_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec68313_865_1_33 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_150 ec68313_865_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec68313_865_1_33 p)) (ec68313_865_1_67 p) ec68313_865_1_150 ec68313_865_1_144 (ec68313_865_1_240 p r (ec68313_865_1_33 p) ec68313_865_1_145 (nat_lit 10000) (ec68313_865_1_234 p r ec68313_865_1_79 (ec68313_865_1_33 p) (ec68313_865_1_225 p) (ec68313_865_1_247 p r))) (ec68313_865_1_232 p r ec68313_865_1_77 (ec68313_865_1_67 p) (ec68313_865_1_224 p) (ec68313_865_1_248 p r))

private theorem ec68313_865_1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_150 ec68313_865_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_258 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec68313_865_1_19 p) ec68313_865_1_21 ((by decide +kernel))).2.2.1

private theorem ec68313_865_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec68313_865_1_57 p) (ec68313_865_1_20 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_138 ec68313_865_1_148) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_236 p r (ec68313_865_1_57 p) (ec68313_865_1_20 p r) ec68313_865_1_138 ec68313_865_1_148 (ec68313_865_1_234 p r ec68313_865_1_75 (ec68313_865_1_57 p) (ec68313_865_1_221 p) (ec68313_865_1_250 p r)) (ec68313_865_1_232 p r ec68313_865_1_81 (ec68313_865_1_20 p r) (ec68313_865_1_228 p) (ec68313_865_1_230 p r))

private theorem ec68313_865_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec68313_865_1_32 p))) (Nat.mul (nat_lit 300) ec68313_865_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_240 p r (ec68313_865_1_32 p) ec68313_865_1_133 (nat_lit 300) (ec68313_865_1_256 p r)

private theorem ec68313_865_1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_71 (ec68313_865_1_214 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_71 ec68313_865_1_80 (ec68313_865_1_214 p) (ec68313_865_1_257 p r)

private theorem ec68313_865_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_71 ec68313_865_1_80 (ec68313_865_1_214 p) (ec68313_865_1_257 p r)

private theorem ec68313_865_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) ec68313_865_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_71 ec68313_865_1_80 (ec68313_865_1_214 p) (ec68313_865_1_257 p r)

private theorem ec68313_865_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 6553599)) ec68313_865_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_188 Bool.false (nat_lit 6553599) (ec68313_865_1_259 p r)

private theorem ec68313_865_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (ec68313_865_1_68 p) ec68313_865_1_140 → @Eq Real (ec68313_865_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec68313_865_1_32 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_137 ec68313_865_1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec68313_865_1_32 p)) (ec68313_865_1_68 p) ec68313_865_1_137 ec68313_865_1_140 (ec68313_865_1_261 p r)

private theorem ec68313_865_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (ec68313_865_1_32 p) ec68313_865_1_134 → @LE.le Real Real.instLE ec68313_865_1_80 (ec68313_865_1_32 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_132 ec68313_865_1_134) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_241 p r ec68313_865_1_80 (ec68313_865_1_32 p) ec68313_865_1_132 ec68313_865_1_134 (ec68313_865_1_263 p r)

private theorem ec68313_865_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_64 (ec68313_865_1_212 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_64 (ec68313_865_1_9 p) (ec68313_865_1_212 p) (ec68313_865_1_262 p r)

private theorem ec68313_865_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (ec68313_865_1_9 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_64 (ec68313_865_1_9 p) (ec68313_865_1_212 p) (ec68313_865_1_262 p r)

private theorem ec68313_865_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec68313_865_1_9 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_64 (ec68313_865_1_9 p) (ec68313_865_1_212 p) (ec68313_865_1_262 p r)

private theorem ec68313_865_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_189 ec68313_865_1_160) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_189 ec68313_865_1_160 Bool.false Bool.false (ec68313_865_1_265 p r)

private theorem ec68313_865_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec68313_865_1_9 p))) (Nat.mul (nat_lit 101) ec68313_865_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_240 p r (ec68313_865_1_9 p) ec68313_865_1_124 (nat_lit 101) (ec68313_865_1_270 p r)

private theorem ec68313_865_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec68313_865_1_9 p)) (Nat.mul (nat_lit 100) ec68313_865_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_243 p r (ec68313_865_1_9 p) ec68313_865_1_126 (nat_lit 100) (ec68313_865_1_269 p r)

private theorem ec68313_865_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_58 ec68313_865_1_13 (ec68313_865_1_209 p) (ec68313_865_1_268 p r)

private theorem ec68313_865_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) ec68313_865_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_58 ec68313_865_1_13 (ec68313_865_1_209 p) (ec68313_865_1_268 p r)

private theorem ec68313_865_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_58 (ec68313_865_1_209 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_58 ec68313_865_1_13 (ec68313_865_1_209 p) (ec68313_865_1_268 p r)

private theorem ec68313_865_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (ec68313_865_1_57 p) ec68313_865_1_139 → @Eq Real (ec68313_865_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec68313_865_1_9 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_130 ec68313_865_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec68313_865_1_9 p)) (ec68313_865_1_57 p) ec68313_865_1_130 ec68313_865_1_139 (ec68313_865_1_272 p r)

private theorem ec68313_865_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec68313_865_1_13) (Nat.mul (nat_lit 256) ec68313_865_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_243 p r ec68313_865_1_13 ec68313_865_1_122 (nat_lit 256) (ec68313_865_1_275 p r)

private theorem ec68313_865_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec68313_865_1_13)) (Nat.mul (nat_lit 10) ec68313_865_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_240 p r ec68313_865_1_13 ec68313_865_1_123 (nat_lit 10) (ec68313_865_1_274 p r)

private theorem ec68313_865_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) ec68313_865_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_52 ec68313_865_1_12 (ec68313_865_1_206 p) (ec68313_865_1_276 p r)

private theorem ec68313_865_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_52 (ec68313_865_1_206 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_52 ec68313_865_1_12 (ec68313_865_1_206 p) (ec68313_865_1_276 p r)

private theorem ec68313_865_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_52 ec68313_865_1_12 (ec68313_865_1_206 p) (ec68313_865_1_276 p r)

private theorem ec68313_865_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) ec68313_865_1_10 ec68313_865_1_116 → @Eq Real ec68313_865_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec68313_865_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_125 ec68313_865_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec68313_865_1_13) ec68313_865_1_10 ec68313_865_1_125 ec68313_865_1_116 (ec68313_865_1_279 p r)

private theorem ec68313_865_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec68313_865_1_12)) (Nat.mul (nat_lit 10) ec68313_865_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_240 p r ec68313_865_1_12 ec68313_865_1_118 (nat_lit 10) (ec68313_865_1_282 p r)

private theorem ec68313_865_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_48 ec68313_865_1_10 (ec68313_865_1_204 p) (ec68313_865_1_281 p r)

private theorem ec68313_865_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) ec68313_865_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_48 ec68313_865_1_10 (ec68313_865_1_204 p) (ec68313_865_1_281 p r)

private theorem ec68313_865_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_48 (ec68313_865_1_204 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_48 ec68313_865_1_10 (ec68313_865_1_204 p) (ec68313_865_1_281 p r)

private theorem ec68313_865_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_10) ec68313_865_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec68313_865_1_25 ec68313_865_1_10)) (Nat.add ec68313_865_1_121 ec68313_865_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec68313_865_1_231 p r) ec68313_865_1_25 ec68313_865_1_10 ec68313_865_1_121 ec68313_865_1_115 (ec68313_865_1_284 p r)

private theorem ec68313_865_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_47 (ec68313_865_1_201 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_47 (ec68313_865_1_60 p) (ec68313_865_1_201 p) (ec68313_865_1_287 p r)

private theorem ec68313_865_1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (ec68313_865_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_47 (ec68313_865_1_60 p) (ec68313_865_1_201 p) (ec68313_865_1_287 p r)

private theorem ec68313_865_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec68313_865_1_60 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_47 (ec68313_865_1_60 p) (ec68313_865_1_201 p) (ec68313_865_1_287 p r)

private theorem ec68313_865_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) ec68313_865_1_34 ec68313_865_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_60 p) ec68313_865_1_34) (Nat.add ec68313_865_1_110 ec68313_865_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_235 p r (ec68313_865_1_60 p) ec68313_865_1_34 ec68313_865_1_110 ec68313_865_1_92 (ec68313_865_1_290 p r)

private theorem ec68313_865_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (ec68313_865_1_70 p) ec68313_865_1_109 → @Eq Real (ec68313_865_1_70 p) (ec68313_865_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_111 ec68313_865_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r (ec68313_865_1_60 p) (ec68313_865_1_70 p) ec68313_865_1_111 ec68313_865_1_109 (ec68313_865_1_291 p r)

private theorem ec68313_865_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec68313_865_1_70 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_45 (ec68313_865_1_70 p) (ec68313_865_1_191 p) (ec68313_865_1_289 p r)

private theorem ec68313_865_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_45 (ec68313_865_1_191 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_45 (ec68313_865_1_70 p) (ec68313_865_1_191 p) (ec68313_865_1_289 p r)

private theorem ec68313_865_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (ec68313_865_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_45 (ec68313_865_1_70 p) (ec68313_865_1_191 p) (ec68313_865_1_289 p r)

private theorem ec68313_865_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec68313_865_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec68313_865_1_32 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_137 ec68313_865_1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_266 p r (ec68313_865_1_232 p r ec68313_865_1_76 (ec68313_865_1_68 p) (ec68313_865_1_223 p) (ec68313_865_1_249 p r))

private theorem ec68313_865_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_137 ec68313_865_1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_297 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec68313_865_1_14 p) ec68313_865_1_18 ((by decide +kernel))).2.2.1

private theorem ec68313_865_1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (ec68313_865_1_9 p) ec68313_865_1_126 → @LE.le Real Real.instLE (ec68313_865_1_70 p) (ec68313_865_1_9 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_108 ec68313_865_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_241 p r (ec68313_865_1_70 p) (ec68313_865_1_9 p) ec68313_865_1_108 ec68313_865_1_126 (ec68313_865_1_294 p r)

private theorem ec68313_865_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) ec68313_865_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_39 ec68313_865_1_11 (ec68313_865_1_186 p) (ec68313_865_1_295 p r)

private theorem ec68313_865_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_39 ec68313_865_1_11 (ec68313_865_1_186 p) (ec68313_865_1_295 p r)

private theorem ec68313_865_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_39 (ec68313_865_1_186 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_39 ec68313_865_1_11 (ec68313_865_1_186 p) (ec68313_865_1_295 p r)

private theorem ec68313_865_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 4294967295999999)) ec68313_865_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_183 Bool.false (nat_lit 4294967295999999) (ec68313_865_1_298 p r)

private theorem ec68313_865_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (ec68313_865_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_38 (ec68313_865_1_59 p) (ec68313_865_1_170 p) (ec68313_865_1_302 p r)

private theorem ec68313_865_1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec68313_865_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_38 (ec68313_865_1_59 p) (ec68313_865_1_170 p) (ec68313_865_1_302 p r)

private theorem ec68313_865_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_38 (ec68313_865_1_170 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_38 (ec68313_865_1_59 p) (ec68313_865_1_170 p) (ec68313_865_1_302 p r)

private theorem ec68313_865_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) ec68313_865_1_80 ec68313_865_1_128 → @Eq Real ec68313_865_1_80 ec68313_865_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_105 ec68313_865_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r ec68313_865_1_11 ec68313_865_1_80 ec68313_865_1_105 ec68313_865_1_128 (ec68313_865_1_301 p r)

private theorem ec68313_865_1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_30 (ec68313_865_1_151 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_30 ec68313_865_1_55 (ec68313_865_1_151 p) (ec68313_865_1_306 p r)

private theorem ec68313_865_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) ec68313_865_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_30 ec68313_865_1_55 (ec68313_865_1_151 p) (ec68313_865_1_306 p r)

private theorem ec68313_865_1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_30 ec68313_865_1_55 (ec68313_865_1_151 p) (ec68313_865_1_306 p r)

private theorem ec68313_865_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) ec68313_865_1_34 ec68313_865_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_59 p) ec68313_865_1_34) (Nat.add ec68313_865_1_100 ec68313_865_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_235 p r (ec68313_865_1_59 p) ec68313_865_1_34 ec68313_865_1_100 ec68313_865_1_92 (ec68313_865_1_304 p r)

private theorem ec68313_865_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (ec68313_865_1_69 p) ec68313_865_1_93 → @Eq Real (ec68313_865_1_69 p) (ec68313_865_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_99 ec68313_865_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r (ec68313_865_1_59 p) (ec68313_865_1_69 p) ec68313_865_1_99 ec68313_865_1_93 (ec68313_865_1_305 p r)

private theorem ec68313_865_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_184 ec68313_865_1_207) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_184 ec68313_865_1_207 Bool.false Bool.false (ec68313_865_1_303 p r)

private theorem ec68313_865_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec68313_865_1_55)) (Nat.mul (nat_lit 594) ec68313_865_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_240 p r ec68313_865_1_55 ec68313_865_1_96 (nat_lit 594) (ec68313_865_1_310 p r)

private theorem ec68313_865_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec68313_865_1_55) (Nat.mul (nat_lit 100) ec68313_865_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_243 p r ec68313_865_1_55 ec68313_865_1_97 (nat_lit 100) (ec68313_865_1_309 p r)

private theorem ec68313_865_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_16 (ec68313_865_1_120 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_16 (ec68313_865_1_69 p) (ec68313_865_1_120 p) (ec68313_865_1_308 p r)

private theorem ec68313_865_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (ec68313_865_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_16 (ec68313_865_1_69 p) (ec68313_865_1_120 p) (ec68313_865_1_308 p r)

private theorem ec68313_865_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec68313_865_1_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_16 (ec68313_865_1_69 p) (ec68313_865_1_120 p) (ec68313_865_1_308 p r)

private theorem ec68313_865_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) ec68313_865_1_12 ec68313_865_1_119 → @Eq Real ec68313_865_1_12 ec68313_865_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_96 ec68313_865_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r ec68313_865_1_55 ec68313_865_1_12 ec68313_865_1_96 ec68313_865_1_119 (ec68313_865_1_310 p r)

private theorem ec68313_865_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec68313_865_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec68313_865_1_9 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_130 ec68313_865_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_277 p r (ec68313_865_1_232 p r ec68313_865_1_75 (ec68313_865_1_57 p) (ec68313_865_1_221 p) (ec68313_865_1_250 p r))

private theorem ec68313_865_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) ec68313_865_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 ec68313_865_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r ec68313_865_1_0 ec68313_865_1_27 (ec68313_865_1_104 p) (ec68313_865_1_316 p r)

private theorem ec68313_865_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec68313_865_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 ec68313_865_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r ec68313_865_1_0 ec68313_865_1_27 (ec68313_865_1_104 p) (ec68313_865_1_316 p r)

private theorem ec68313_865_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) ec68313_865_1_0 (ec68313_865_1_104 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_233 p r ec68313_865_1_0 ec68313_865_1_27 (ec68313_865_1_104 p) (ec68313_865_1_316 p r)

private theorem ec68313_865_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_130 ec68313_865_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_320 p r (ec68313_865_1_43 p).2.1

private theorem ec68313_865_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec68313_865_1_13) ec68313_865_1_127 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec68313_865_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec68313_865_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_101 ec68313_865_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_241 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec68313_865_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec68313_865_1_13) ec68313_865_1_101 ec68313_865_1_127 (ec68313_865_1_314 p r)

private theorem ec68313_865_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (ec68313_865_1_33 p) ec68313_865_1_147 → @LE.le Real Real.instLE (ec68313_865_1_69 p) (ec68313_865_1_33 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_90 ec68313_865_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_241 p r (ec68313_865_1_69 p) (ec68313_865_1_33 p) ec68313_865_1_90 ec68313_865_1_147 (ec68313_865_1_318 p r)

private theorem ec68313_865_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec68313_865_1_80 (ec68313_865_1_32 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_132 ec68313_865_1_134) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_267 p r (ec68313_865_1_255 p r)

private theorem ec68313_865_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (ec68313_865_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec68313_865_1_82 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_232 p r (nat_lit 1) (ec68313_865_1_91 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 412917888188442256524)) (ec68313_865_1_323 p r)

private theorem ec68313_865_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec68313_865_1_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec68313_865_1_82 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_234 p r (nat_lit 1) (ec68313_865_1_91 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 412917888188442256524)) (ec68313_865_1_323 p r)

private theorem ec68313_865_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec68313_865_1_27)) (Nat.mul (nat_lit 69) ec68313_865_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_240 p r ec68313_865_1_27 ec68313_865_1_88 (nat_lit 69) (ec68313_865_1_322 p r)

private theorem ec68313_865_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec68313_865_1_27) (Nat.mul (nat_lit 1048576) ec68313_865_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_243 p r ec68313_865_1_27 ec68313_865_1_87 (nat_lit 1048576) (ec68313_865_1_321 p r)

private theorem ec68313_865_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec68313_865_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_180 Bool.false (nat_lit 99) (ec68313_865_1_324 p r)

private theorem ec68313_865_1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec68313_865_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec68313_865_1_9 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_135 ec68313_865_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_254 p r (ec68313_865_1_273 p r)

private theorem ec68313_865_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_135 ec68313_865_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_333 p r (ec68313_865_1_44 p).2.1

private theorem ec68313_865_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec68313_865_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add (nat_lit 0) ec68313_865_1_87) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_236 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec68313_865_1_27 (nat_lit 0) ec68313_865_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec68313_865_1_231 p r)) (ec68313_865_1_321 p r)

private theorem ec68313_865_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add (nat_lit 0) ec68313_865_1_87) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_335 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec68313_865_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec68313_865_1_55) ec68313_865_1_102 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec68313_865_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec68313_865_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_94 ec68313_865_1_102) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_236 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec68313_865_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec68313_865_1_55) ec68313_865_1_94 ec68313_865_1_102 (ec68313_865_1_330 p r)

private theorem ec68313_865_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_56 p) ec68313_865_1_12) ec68313_865_1_176 → @Eq Real (ec68313_865_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_56 p) ec68313_865_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_86 ec68313_865_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_238 p r (ec68313_865_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_56 p) ec68313_865_1_12) ec68313_865_1_86 ec68313_865_1_176 (ec68313_865_1_329 p r)

private theorem ec68313_865_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_132 ec68313_865_1_134) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_327 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec68313_865_1_78 (ec68313_865_1_14 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec68313_865_1_23 ec68313_865_1_103 (Nat.add ec68313_865_1_41 ec68313_865_1_53) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec68313_865_1_78 (nat_lit 0) (ec68313_865_1_26 ec68313_865_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec68313_865_1_117) (ec68313_865_1_114 ec68313_865_1_2 ec68313_865_1_78 ec68313_865_1_40 ec68313_865_1_113) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec68313_865_1_117 ec68313_865_1_41 ec68313_865_1_53 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec68313_865_1_117 ec68313_865_1_37 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec68313_865_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec68313_865_1_27 (nat_lit 0) ec68313_865_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec68313_865_1_117) (ec68313_865_1_112 (nat_lit 1) ec68313_865_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec68313_865_1_190) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec68313_865_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec68313_865_1_27) ec68313_865_1_78 ec68313_865_1_35 ec68313_865_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec68313_865_1_117 ec68313_865_1_27 ec68313_865_1_31 (nat_lit 10000000000) (ec68313_865_1_114 (nat_lit 1) ec68313_865_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec68313_865_1_190)) (ec68313_865_1_112 ec68313_865_1_2 ec68313_865_1_78 ec68313_865_1_40 ec68313_865_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec68313_865_1_78 ec68313_865_1_27 Bool.false (nat_lit 10000000000) (nat_lit 0) ec68313_865_1_74)))))

private theorem ec68313_865_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec68313_865_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_178 Bool.false (nat_lit 99) (ec68313_865_1_334 p r)

private theorem ec68313_865_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 29450792075159142330)) ec68313_865_1_95) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_95 Bool.true (nat_lit 29450792075159142330) (ec68313_865_1_336 p r)

private theorem ec68313_865_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_56 p) ec68313_865_1_12) (Nat.add ec68313_865_1_136 ec68313_865_1_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_253 p r (ec68313_865_1_280 p r)

private theorem ec68313_865_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 1288490188799999999)) ec68313_865_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_177 Bool.false (nat_lit 1288490188799999999) (ec68313_865_1_339 p r)

private theorem ec68313_865_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_182 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_181 ec68313_865_1_182) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_181 ec68313_865_1_182 Bool.false Bool.false (ec68313_865_1_340 p r)

private theorem ec68313_865_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec68313_865_1_69 p) (ec68313_865_1_33 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_90 ec68313_865_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_326 p r (ec68313_865_1_232 p r ec68313_865_1_79 (ec68313_865_1_33 p) (ec68313_865_1_225 p) (ec68313_865_1_247 p r))

private theorem ec68313_865_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_90 ec68313_865_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_345 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec68313_865_1_65 p) (ec68313_865_1_19 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec68313_865_1_61 p).1)

private theorem ec68313_865_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec68313_865_1_20 p r) (ec68313_865_1_91 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_149 ec68313_865_1_85) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_241 p r (ec68313_865_1_20 p r) (ec68313_865_1_91 p) ec68313_865_1_149 ec68313_865_1_85 (ec68313_865_1_234 p r ec68313_865_1_81 (ec68313_865_1_20 p r) (ec68313_865_1_228 p) (ec68313_865_1_230 p r)) (ec68313_865_1_328 p r)

private theorem ec68313_865_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_149 ec68313_865_1_85) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_347 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec68313_865_1_1 p r) (ec68313_865_1_89 p) (ec68313_865_1_24 p r).2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec68313_865_1_49 p) (ec68313_865_1_1 p r) (ec68313_865_1_129 p) (ec68313_865_1_24 p r).1))

private theorem ec68313_865_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 65535999999)) ec68313_865_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_172 Bool.false (nat_lit 65535999999) (ec68313_865_1_346 p r)

private theorem ec68313_865_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec68313_865_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_171 Bool.false (nat_lit 99) (ec68313_865_1_348 p r)

private theorem ec68313_865_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_210 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_175 ec68313_865_1_210) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_175 ec68313_865_1_210 Bool.false Bool.true (ec68313_865_1_349 p r)

private theorem ec68313_865_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_98 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_173 ec68313_865_1_98) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_173 ec68313_865_1_98 Bool.false Bool.true (ec68313_865_1_350 p r)

private theorem ec68313_865_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec68313_865_1_80 ec68313_865_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_105 ec68313_865_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_307 p r (ec68313_865_1_264 p r)

private theorem ec68313_865_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_105 ec68313_865_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_353 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec68313_865_1_78 Bool.false (nat_lit 10000000000) (nat_lit 1) ec68313_865_1_74)

private theorem ec68313_865_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec68313_865_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec68313_865_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_125 ec68313_865_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_283 p r (ec68313_865_1_286 p r)

private theorem ec68313_865_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_125 ec68313_865_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_355 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec68313_865_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec68313_865_1_70 p) (ec68313_865_1_9 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_108 ec68313_865_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_299 p r (ec68313_865_1_269 p r)

private theorem ec68313_865_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_108 ec68313_865_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_357 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec68313_865_1_63 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec68313_865_1_7 p) (ec68313_865_1_66 p))

private theorem ec68313_865_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 1288490188799999999)) ec68313_865_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_165 Bool.false (nat_lit 1288490188799999999) (ec68313_865_1_354 p r)

private theorem ec68313_865_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 1288490188799999999)) ec68313_865_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_169 Bool.false (nat_lit 1288490188799999999) (ec68313_865_1_356 p r)

private theorem ec68313_865_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec68313_865_1_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_164 Bool.false (nat_lit 99) (ec68313_865_1_358 p r)

private theorem ec68313_865_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec68313_865_1_25 ec68313_865_1_10)) (Nat.add ec68313_865_1_121 ec68313_865_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_288 p r (ec68313_865_1_285 p r)

private theorem ec68313_865_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_174 ec68313_865_1_179) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_174 ec68313_865_1_179 Bool.false Bool.false (ec68313_865_1_360 p r)

private theorem ec68313_865_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) ec68313_865_1_11 ec68313_865_1_106 → @Eq Real ec68313_865_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec68313_865_1_25 ec68313_865_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_166 ec68313_865_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_237 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec68313_865_1_25 ec68313_865_1_10) ec68313_865_1_11 ec68313_865_1_166 ec68313_865_1_106 (ec68313_865_1_362 p r)

private theorem ec68313_865_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_168 ec68313_865_1_196) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_168 ec68313_865_1_196 Bool.false Bool.true (ec68313_865_1_361 p r)

private theorem ec68313_865_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec68313_865_1_70 p) (ec68313_865_1_60 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_111 ec68313_865_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_293 p r (ec68313_865_1_296 p r)

private theorem ec68313_865_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_111 ec68313_865_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_366 p r (ec68313_865_1_62 p).2

private theorem ec68313_865_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec68313_865_1_12 ec68313_865_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_96 ec68313_865_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_319 p r (ec68313_865_1_280 p r)

private theorem ec68313_865_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_96 ec68313_865_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_368 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec68313_865_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec68313_865_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_159 Bool.false (nat_lit 99) (ec68313_865_1_367 p r)

private theorem ec68313_865_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec68313_865_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec68313_865_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_101 ec68313_865_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_325 p r (ec68313_865_1_278 p r)

private theorem ec68313_865_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_101 ec68313_865_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_371 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec68313_865_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 12884901887999999899)) ec68313_865_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_158 Bool.false (nat_lit 12884901887999999899) (ec68313_865_1_369 p r)

private theorem ec68313_865_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 50331647999999999)) ec68313_865_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_162 Bool.false (nat_lit 50331647999999999) (ec68313_865_1_372 p r)

private theorem ec68313_865_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_167 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_163 ec68313_865_1_167) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_163 ec68313_865_1_167 Bool.false Bool.false (ec68313_865_1_374 p r)

private theorem ec68313_865_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_60 p) ec68313_865_1_34) (Nat.add ec68313_865_1_110 ec68313_865_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_292 p r (ec68313_865_1_331 p r)

private theorem ec68313_865_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec68313_865_1_69 p) (ec68313_865_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_99 ec68313_865_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_312 p r (ec68313_865_1_317 p r)

private theorem ec68313_865_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_99 ec68313_865_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_377 p r (ec68313_865_1_61 p).2

private theorem ec68313_865_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 65535999999)) ec68313_865_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_153 Bool.false (nat_lit 65535999999) (ec68313_865_1_378 p r)

private theorem ec68313_865_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec68313_865_1_231 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_59 p) ec68313_865_1_34) (Nat.add ec68313_865_1_100 ec68313_865_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_311 p r (ec68313_865_1_331 p r)

private theorem ec68313_865_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_156 ec68313_865_1_161) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_156 ec68313_865_1_161 Bool.false Bool.false (ec68313_865_1_379 p r)

private theorem ec68313_865_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec68313_865_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec68313_865_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_94 ec68313_865_1_102) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_337 p r (ec68313_865_1_315 p r)

private theorem ec68313_865_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_94 ec68313_865_1_102) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_382 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec68313_865_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 427819007999999998)) ec68313_865_1_154) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_154 Bool.true (nat_lit 427819007999999998) (ec68313_865_1_383 p r)

private theorem ec68313_865_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_155 ec68313_865_1_202) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_155 ec68313_865_1_202 Bool.true Bool.false (ec68313_865_1_384 p r)

private theorem ec68313_865_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec68313_865_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_60 p) ec68313_865_1_34) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_146 ec68313_865_1_157) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_236 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec68313_865_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_60 p) ec68313_865_1_34) ec68313_865_1_146 ec68313_865_1_157 (ec68313_865_1_240 p r (ec68313_865_1_67 p) ec68313_865_1_142 (nat_lit 65536) (ec68313_865_1_234 p r ec68313_865_1_77 (ec68313_865_1_67 p) (ec68313_865_1_224 p) (ec68313_865_1_248 p r))) (ec68313_865_1_376 p r)

private theorem ec68313_865_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_146 ec68313_865_1_157) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_386 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec68313_865_1_60 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec68313_865_1_19 p) ec68313_865_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec68313_865_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_181 ec68313_865_1_182) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_344 p r (ec68313_865_1_332 p r)

private theorem ec68313_865_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec68313_865_1_199) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_199 Bool.true (nat_lit 99) (ec68313_865_1_387 p r)

private theorem ec68313_865_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec68313_865_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_56 p) ec68313_865_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_86 ec68313_865_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_338 p r (ec68313_865_1_342 p r)

private theorem ec68313_865_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_86 ec68313_865_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_390 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec68313_865_1_89 p) (ec68313_865_1_49 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec68313_865_1_54 (ec68313_865_1_49 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec68313_865_1_129 p))

private theorem ec68313_865_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_189 ec68313_865_1_160) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_271 p r (ec68313_865_1_373 p r)

private theorem ec68313_865_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec68313_865_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_193 Bool.false (nat_lit 99) (ec68313_865_1_391 p r)

private theorem ec68313_865_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_208 ec68313_865_1_216) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_208 ec68313_865_1_216 Bool.false Bool.false (ec68313_865_1_388 p r)

private theorem ec68313_865_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_213 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_200 ec68313_865_1_213) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_200 ec68313_865_1_213 Bool.true Bool.true (ec68313_865_1_389 p r)

private theorem ec68313_865_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec68313_865_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec68313_865_1_25 ec68313_865_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_166 ec68313_865_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_364 p r (ec68313_865_1_300 p r)

private theorem ec68313_865_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_166 ec68313_865_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_396 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec68313_865_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec68313_865_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_59 p) ec68313_865_1_34) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_143 ec68313_865_1_152) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_236 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec68313_865_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec68313_865_1_59 p) ec68313_865_1_34) ec68313_865_1_143 ec68313_865_1_152 (ec68313_865_1_240 p r (ec68313_865_1_68 p) ec68313_865_1_141 (nat_lit 65536) (ec68313_865_1_234 p r ec68313_865_1_76 (ec68313_865_1_68 p) (ec68313_865_1_223 p) (ec68313_865_1_249 p r))) (ec68313_865_1_380 p r)

private theorem ec68313_865_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_143 ec68313_865_1_152) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_398 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec68313_865_1_59 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec68313_865_1_14 p) ec68313_865_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec68313_865_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 1288490188799999999)) ec68313_865_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_192 Bool.false (nat_lit 1288490188799999999) (ec68313_865_1_397 p r)

private theorem ec68313_865_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_173 ec68313_865_1_98) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_352 p r (ec68313_865_1_341 p r)

private theorem ec68313_865_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.mul (Nat.succ (nat_lit 65535999999)) ec68313_865_1_194) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_242 p r ec68313_865_1_194 Bool.true (nat_lit 65535999999) (ec68313_865_1_399 p r)

private theorem ec68313_865_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_197 ec68313_865_1_205) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_197 ec68313_865_1_205 Bool.false Bool.false (ec68313_865_1_400 p r)

private theorem ec68313_865_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_211 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_195 ec68313_865_1_211) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_195 ec68313_865_1_211 Bool.true Bool.true (ec68313_865_1_401 p r)

private theorem ec68313_865_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_174 ec68313_865_1_179) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_363 p r (ec68313_865_1_343 p r)

private theorem ec68313_865_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_184 ec68313_865_1_207) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_313 p r (ec68313_865_1_392 p r)

private theorem ec68313_865_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_163 ec68313_865_1_167) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_375 p r (ec68313_865_1_359 p r)

private theorem ec68313_865_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_218 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_203 ec68313_865_1_218) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_203 ec68313_865_1_218 Bool.false Bool.false (ec68313_865_1_407 p r)

private theorem ec68313_865_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_156 ec68313_865_1_161) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_381 p r (ec68313_865_1_370 p r)

private theorem ec68313_865_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_168 ec68313_865_1_196) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_365 p r (ec68313_865_1_402 p r)

private theorem ec68313_865_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_197 ec68313_865_1_205) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_403 p r (ec68313_865_1_405 p r)

private theorem ec68313_865_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_175 ec68313_865_1_210) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_351 p r (ec68313_865_1_410 p r)

private theorem ec68313_865_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_222 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_217 ec68313_865_1_222) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_217 ec68313_865_1_222 Bool.true Bool.true (ec68313_865_1_412 p r)

private theorem ec68313_865_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_208 ec68313_865_1_216) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_394 p r (ec68313_865_1_406 p r)

private theorem ec68313_865_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_155 ec68313_865_1_202) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_385 p r (ec68313_865_1_409 p r)

private theorem ec68313_865_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_195 ec68313_865_1_211) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_404 p r (ec68313_865_1_415 p r)

private theorem ec68313_865_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_220 ec68313_865_1_227) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_220 ec68313_865_1_227 Bool.true Bool.false (ec68313_865_1_416 p r)

private theorem ec68313_865_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_203 ec68313_865_1_218) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_408 p r (ec68313_865_1_411 p r)

private theorem ec68313_865_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_244 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_226 ec68313_865_1_244) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_226 ec68313_865_1_244 Bool.false Bool.true (ec68313_865_1_418 p r)

private theorem ec68313_865_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_220 ec68313_865_1_227) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_417 p r (ec68313_865_1_414 p r)

private theorem ec68313_865_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) ec68313_865_1_246 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec68313_865_1_231 p r) (Nat.add ec68313_865_1_245 ec68313_865_1_246) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec68313_865_1_239 p r ec68313_865_1_245 ec68313_865_1_246 Bool.true Bool.true (ec68313_865_1_420 p r)

private theorem ec68313_865_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real Real.instLE (ec68313_865_1_1 p r) (ec68313_865_1_51 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real Real.instLE (ec68313_865_1_1 p r) (ec68313_865_1_51 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 412917888188442256524) ec68313_865_1_82 (ec68313_865_1_229 p r) (Nat.add ec68313_865_1_245 ec68313_865_1_246) (ec68313_865_1_421 p r (ec68313_865_1_419 p r (ec68313_865_1_413 p r (ec68313_865_1_395 p r (ec68313_865_1_239 p r ec68313_865_1_187 ec68313_865_1_198 Bool.true Bool.false (ec68313_865_1_242 p r ec68313_865_1_185 Bool.true (nat_lit 99) (ec68313_865_1_260 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec68313_865_1_51 p) (ec68313_865_1_422 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec68313_865_1_422 p r) (ec68313_865_1_51 p) h) ((ec68313_865_1_43 p).1 (ec68313_865_1_107 p))))) (ec68313_865_1_393 p r)))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Transport for a target and congruent replacements. -/
theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad_q842 p P str (L := r.pad)
    (by 
          exact (@Classical.byContradiction (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) fun (h : Not (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 50))).1 (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2.2.2.2.2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) h)) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2.2.2.2.2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 50))).1 (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2.2.2.2.2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) h))))))) ((by decide +kernel)))) (by 
                                             exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec68313_865_1_1 p r) (ec68313_865_1_51 p)) (ec68313_865_1_423 p r)))
  exact r.realize_q842 b (expand p (b.canMove_q842 str)) y hy small cong

end OAI.NumberTheory.ABC.Effective.Fold
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_MvPolynomial_Sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting variables into two blocks

API for `MvPolynomial.sumAlgEquiv`: coefficient and degree formulas;
compatibility with change of coefficients, substitution and ℓ¹-(semi)norms.
-/

section
noncomputable section

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ : Type*}

namespace MvPolynomial

variable {R S : Type*}

section

variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p

end

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_WeightsCoeffL
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking coefficients in one block

Here `coeffL m` extracts a coefficient in the *left* variable block in `σ ⊕ τ`.
It lowers the weighted degree by the weight of the extracted monomial.

For sums reconstructing the polynomial we take as index set
`(sumAlgEquiv R σ τ f).support`. Equivalently, the set of
`m` such that `coeffL m f ≠ 0`.

The last section collects substitution and naturality formulas.
-/

section
noncomputable section

variable {σ τ υ R S : Type*}

namespace OAI.NumberTheory.ABC.Witt

open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)

variable {m n f g}

/-! ## Degree bounds -/

variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}

theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

/-! ## Naturality -/

/-- Intertwine substitution and extraction. This version outputs
an ordinary coefficient; `hom_coeffL` below outputs `coeffL`. -/
theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl

theorem hom_coeffL {F G : Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i, ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc, sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl, sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr, sumAlgEquiv_rename_inr]

variable [Algebra R S]

theorem aeval_coeffL (x : τ → MvPolynomial υ S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X, aeval_X]; rfl

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Extract
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A coefficient-extraction transform

We use the same transform twice in the proof of `TargetLemma`: once to take
a coefficient after scaling by a formal variable, and once for invariant
differentiation with a scale factor. We develop basic formulas here,
including compatibility with linear change (`pull_extract`),
dehomogenization (`exists_slice`) and evaluation (`waeval_scaledDiff`).

The first use avoids enlarging the field to get a nonzero restriction.
A nonzero f remains nonzero under the substitution (Unitriangular,U): specialize
to U = Y, T = X/Y over the fraction field. So for some monomial n the
slice `[U^n] f(UX,UY)` is nonzero on the chart (T,1).
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ ι τ R : Type*} [CommRing R]
variable (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R))
variable (m : σ →₀ ℕ) (f : WP ι s R)

lemma waeval_extract_poly (x : ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i : ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    conv_rhs => rw [W.slot_map, rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]

lemma pull_extract (c : Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η : Fin 2 → W p s (MvPolynomial σ R)}
    (h : (c.map (W.map C)).mulVec η = δ) (f : WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]

/-! ## Scaling and dehomogenization -/

/-! ## Scaling and differentiation -/

end OAI.NumberTheory.ABC.Vanishing
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Shear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A coefficient identity for monomial substitution

Multiplying each indeterminate by a power of one fixed indeterminate
is injective on monomials. We'll use this in the proof of the stability
lemma for divisibility-after-power-substitution.
-/

section

namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial

noncomputable section

namespace Shear

variable {σ R : Type*} [CommSemiring R] (b : σ) (r : σ → ℕ)

lemma move_injective : Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h

lemma send_monomial (m : σ →₀ ℕ) (x : R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send, aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul, mul_comm _ (m.prod (fun i k => X i ^ k)),
    ← mul_assoc, algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rfl

lemma coeff_move_send (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial, coeff_monomial, (move_injective b r).eq_iff]
  | add _ _ hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

end Shear
end
end OAI.NumberTheory.ABC.Vanishing
end
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Stability
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Divisibility under translation

Here we prove `wit:stability` from §3.2 of “Witt jets, the abc conjecture, and
uniform heights on marked curves”. The result is `Stability.translation`,
over any coefficient ring of characteristic p, with a convenient
specialization `stability` (see `Statement`).

Assume `f(G^e,Y)` has order ≥ b in the base slot G₀.

* Then so does `f(G^e Z,Y)` with a new Witt variable Z. Rather than argue
  by density, substitute Z ← [Z₀]^e · (1,Z₁,Z₂,...). This is injective on
  monomials (cf. `Shear`), preserves G₀-order and makes Z into an e-th power
  by nilpotent lifting.
* Now in `f(G^e Z + Δ,Y)`, give slot j of Δ weight k p^j for k ≥ e+s−1.
  The substitution Δ ← [G₀]^k Δ is again injective on monomials, adding
  the Δ cost to G₀-order. Since G^e divides [G₀]^k at Witt length s, the
  resulting perturbation can be absorbed in the factor Z (using the previous
  step first, to avoid truncating and extracting roots here).
* Specialize the result at any Witt vectors of polynomials respecting
  these weight lower bounds.
-/

namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

noncomputable section

namespace Stability

/-! ## Preliminaries -/

variable {p s e k : ℕ} {R : Type*} [Fact p.Prime] [NeZero s] [CommRing R]

section
variable [CharP R p]

/-- Extracting a root at base 1, by nilpotent lifting. -/
lemma root (he : ¬ p ∣ e) (x : W p s R) (hx : W.base x = 1) :
    ∃ u, u ^ e = x := by
  let P := Polynomial.X ^ e - Polynomial.C x
  have hi : IsNilpotent (Polynomial.aeval (1 : W p s R) P) :=
    ⟨s, W.pow_s_eq_zero (by simp [P, hx])⟩
  have hd : IsUnit (Polynomial.aeval (1 : W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P, Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r, ⟨_, hr⟩, _⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r, by simpa [P, sub_eq_zero] using hr⟩

lemma dvd_teich_power (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)

end

variable {σ : Type*}

lemma low_of_shear {r : σ → ℕ} {w v : σ → ℝ} {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    rwa [mem_support_iff, Shear.coeff_move_send, ← mem_support_iff]
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]

omit [NeZero s] in
lemma map_wx_same (b : σ × Fin s) {r : σ × Fin s → ℕ}
    (i : σ) (h : ∀ j, r (i, j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map, slot_wx, Shear.send_X, h, pow_zero, one_mul]

omit [NeZero s] in
lemma algHom_binary {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g : A →ₐ[R] B) (x y : W p s A) (f : WP (Fin 2) s R) :
    g (waeval ![x, y] f) = waeval ![W.map g x, W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f

variable {w : σ → ℝ} {b : ℝ} {f : WP (Fin 2) s R}

lemma on_power (hw : ∀ i, 0 ≤ w i) (hf : Low xBase b (powX p e f))
    (G Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e, Y] f) := by
  have h : Low w b (waeval ![G, Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h

/-! ## The four formal variables, and their weight -/

open Var

omit [NeZero s] in
lemma cost_nonneg (p k : ℕ) (i : Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity

lemma specialize (hw : ∀ i, 0 ≤ w i)
    {P : WP Var s R} (hP : Low (cost p k) b P)
    (G Z Δ Y : W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i, j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw

lemma low_g : Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])

/-! ## First shear: adding Z as a factor -/

variable [CharP R p]

lemma z_root (he : ¬ p ∣ e) :
    ∃ v : W p s (WP Var s R),
      W.map (Shear.send (z, 0) (rZ p e)) (wx z) = v ^ e := by
  let U : W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z, j)
  obtain ⟨u, hu⟩ := root he U (by simp [W.base_apply, U])
  refine ⟨W.teich (X (z, 0)) * u, ?_⟩
  rw [mul_pow, ← map_pow, hu]
  refine W.ext fun j => ?_
  rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
  by_cases hj : j.val = 0
  · have he' : 0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ, U, ← pow_succ, Nat.sub_add_cancel he']
  · simp [rZ, U, hj]

lemma formal_factor (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g ^ e * wx z, wx y] f) := by
  -- Z₀ has weight zero, so this shear does not change orders.
  apply low_of_shear (r := rZ p e) (b := (z, 0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary, map_mul, map_pow, hv, ← mul_pow, map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)

lemma on_product (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    (hw : ∀ i, 0 ≤ w i) (G Z Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e * Z, Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary, map_mul, map_pow, map_waeval_wx, map_waeval_wx, map_waeval_wx] at h

/-! ## Second shear: adding the perturbation -/

lemma shear_dvd (hk : s + e ≤ k + 1) :
    wx (p := p) (s := s) (R := R) g ^ e ∣
      W.map (Shear.send (g, 0) (rΔ p k)) (wx δ) := by
  have h : W.map (Shear.send (g, 0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g)) ^ k * wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _

lemma formal_translation (hk : s + e ≤ k + 1)
    (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g ^ e * wx z + wx δ, wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g, 0)) (v := cost p 0)
  · rintro ⟨i, j⟩
    cases i <;> simp [cost, rΔ]
  obtain ⟨v, hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary, map_add, map_mul, map_pow, map_wx_same _ g (fun _ => rfl), hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g

/-- Power divisibility under translation (`wit:stability`). Here `k = e+s−1` suffices. -/
theorem translation (hw : ∀ i, 0 ≤ w i)
    (hk : s + e ≤ k + 1) (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    {G Z Δ Y : W p s (MvPolynomial σ R)} (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval ![G ^ e * Z + Δ, Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary, map_add, map_mul, map_pow, map_waeval_wx, map_waeval_wx,
    map_waeval_wx, map_waeval_wx] at h

end Stability

/-- Power divisibility under translation (convenient parameters for §4). -/
theorem stability : StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk : s + e ≤ e*s + 1 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one, add_mul, mul_add, mul_one, one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])

end

end OAI.NumberTheory.ABC.Vanishing
end

section
-- module Solutions.OAIQ842AE.ABC_Vanishing_Bounds
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds after extraction

Scaling, differentiating and the more general `extract` respect the degree bound,
with controlled losses in the two directional vanishing conditions. Stability
does the essential work on the power condition. We budget the losses with
`WithLoss`: zero loss at the start from the conditions in `Count.Strong`, and
at the end `DirGood` if the loss fits.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R]
variable {d : ℝ} {f : WP (Fin 2) s R}

/-! ## Degree -/

/-! ## One extraction step -/

variable {w : σ → ℝ}

omit [Fact p.Prime] in
lemma low_waeval (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} (hx : WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h : i = 0
  · subst i
    simpa [xWt, wt] using hx j
  · rw [xWt, ite_eq_right h]
    exact Low.any hw

private lemma low_left {τ : Type} {x : W p s (MvPolynomial σ R)}
    {v : τ → ℝ} (hx : WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl

section

variable {u : W p s (MvPolynomial σ R)} {δ : Fin 2 → W p s (MvPolynomial σ R)}
variable {m : σ →₀ ℕ}

lemma low_extract (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    (hδ : WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i, 0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact _root_.OAI.NumberTheory.ABC.Witt.wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1 : ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Low.X (by simp [xWt, wt])

variable [NeZero s] [CharP R p]

private lemma low_product_waeval {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} {g z Δ : W p s (MvPolynomial σ R)}
    (hx : x 0 = g^e * z + Δ) (hg : Low w 1 (W.base g)) (hΔ : WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e * z + Δ, x 1] from funext (Fin.forall_fin_two.mpr ⟨hx, rfl⟩)]
  exact stability hw he hep hf hg hΔ

/-- Loss of power divisibility from extraction.
We charge `e*s` times the weight on coefficient variables, plus the G-base
weight. Then `δ 0` is small enough to apply stability *before* extraction.
Taking the desired coefficient costs `e*s` times its weight. -/
lemma low_powX_extract {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i) (hδ : WLow w 1 (δ 0)) :
    Low xBase (d - e*s * Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes : 0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i, 0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX, waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero, map_pow, mul_comm]
  · rw [W.base_map, base_wx, rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)

end

/-! ## Tracking the losses -/

variable [NeZero s] {ε D L : ℝ}

lemma start_loss (hf : Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1, fun e he _ => by rw [mul_zero, sub_zero]; exact hf.2 e he⟩

lemma end_loss (hf : WithLoss p ε D L f)
    (hL : 0 ≤ L) (h : 2 * (s:ℝ) * L ≤ ε * D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_, fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h, hL, mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]

variable [CharP R p]

lemma loss_extract (hf : WithLoss p ε D L f) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : WLow w 1 (δ 0)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ

/-- Same loss after a linear change. Use right inverse to transform the
translation; this respects its lower bound. -/
lemma loss_pull_extract {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D L (pull c f)) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i, WLow w 1 (δ i)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d, hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη : (c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hd,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i) * δ i)
  rw [← zero_add (1 : ℝ)]
  exact WLow.map_C.mul (hδ i)

end OAI.NumberTheory.ABC.Vanishing
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_DirectionalLoss
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directional vanishing budgets

Track `ABC.Vanishing.WithLoss` simultaneously in all directions.
Loss is additive under products. Raising the nominal degree by `2 * r`
can be paid for with additional loss `r`. Differentiation costs the
weight of the invariant derivative (the seed stability argument).
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Count ABC.Vanishing MvPolynomial

variable {p s : ℕ}

variable [NeZero s]

namespace Loss
variable [Fact p.Prime] {R ι : Type} [CommRing R] {ε D D' L L' : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)} {f g : WP (Fin 2) s R}

theorem mono (hf : Loss p ε D L c f) (h : L ≤ L') : Loss p ε D L' c f := by
  intro i
  refine ⟨(hf i).1.mono (by gcongr), fun e he hep => ?_⟩
  exact ((hf i).2 e he hep).mono (by gcongr)

theorem mul_right (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (f * g) :=
  mul_comm g f ▸ hf.mul_left g

theorem list_prod_of_le {l : List (WP (Fin 2) s R)} {n : ℕ}
    (h : ∀ f ∈ l, Loss p ε D L c f) (hn : n ≤ l.length) :
    Loss p ε (n * D) (n * L) c l.prod := by
  induction n generalizing l with
  | zero => simpa only [Nat.cast_zero, zero_mul] using
      (any (ε := ε) (c := c) (f := l.prod))
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons f l =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, Nat.cast_succ, add_comm _ 1, add_mul, one_mul, add_mul, one_mul]
      exact mul h.1 (ih h.2 (Nat.le_of_succ_le_succ hn))

theorem raise (hf : Loss p ε D L c f) (hε : 0 ≤ ε) {r : ℝ} (hr : 0 ≤ r) :
    Loss p ε (D + 2 * r) (L + r) c f := by
  intro i
  refine ⟨(hf i).1.mono (by linarith only [mul_nonneg hε hr]), fun e he hep => ?_⟩
  have hs : 1 ≤ (s : ℝ) := Nat.one_le_cast.mpr (NeZero.pos s)
  have h : e * r ≤ (e : ℝ) * s * r :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs) hr
  exact ((hf i).2 e he hep).mono (by
    linarith only [hr, h, show 0 ≤ ε * e * r by positivity])

protected theorem invDeriv [CharP R p] (hf : Loss p ε D L c f)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    (m : Fin 2 × Fin s →₀ ℕ) :
    Loss p ε D (L + Finsupp.weight (wt p) m) c (invDeriv p m f) := by
  have eq : extract 1 (wx (p := p)) m f = invDeriv p m f := by
    simp only [extract, map_one, one_mul]; rfl
  rw [← eq]
  exact fun i => loss_pull_extract (hc i) (hf i) (_root_.OAI.NumberTheory.ABC.Witt.wt_nonneg p) 1 (fun _ => WLow.wx) m

end Loss
end OAI.NumberTheory.ABC.Effective.Line
end
end

section
-- module Solutions.OAIQ842AE.ABC_Zero_Difference
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating an infinitesimal translation

Finite-difference trick for computing a p-th iterate from a p-fold
translation in characteristic p.
-/

section

namespace OAI.NumberTheory.ABC.Zero
open Polynomial fwdDiff

variable {A M R : Type*} [AddCommMonoid M] [CommRing R]

/-- Over a ring of characteristic p, p forward differences give
one forward difference in p times the original direction. -/
theorem iterate_diff_p (p : ℕ) [Fact p.Prime] [CharP R p] (h : M)
    (f : M → R) (x : M) :
    Δ_[h]^[p] f x = f (x + p • h) - f x := by
  have hp : p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim

/-- Suppose a family of functions on `M` with values in `R[X]` admits
finite expansion in the shift `h`: translation by `h` changes each
function by `X` times its derivative (also in the family), plus higher
terms `X^j` times higher derivatives. Then n-fold forward difference
starts with `X^n` times the n-fold iterated derivative at `X = 0`. -/
theorem iterate_diff_coeff (F : A → M → R[X]) (h : M) (D : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (x : M) (n : ℕ) (f : A) (m : ℕ) (hm : m ≤ n) :
    (Δ_[h]^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S, h0, h1, hS⟩ := step f
    have e : Δ_[h] (F f) = ∑ j ∈ S, (X ^ j : R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega), ite_eq_left (by omega), Function.iterate_succ_apply]
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · rfl

/-- If translation by `p • h` has an expansion in `X ^ p` with first coefficient
`E 1`, this forces the p-fold iterate of `D 1` on evaluation at zero in `X`. -/
theorem iterate_infinitesimal (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : A → M → R[X]) (h : M) (D E : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (step' : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + p • h) - F f x = ∑ j ∈ S, (X ^ p) ^ j * F (E j f) x)
    (x : M) (f : A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S, h0, h1, hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [ite_eq_left rfl, iterate_diff_p, hS, finsetSum_coeff] at aux
  rw [← aux, Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  · intro j hj jne
    have : j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have : p < p * j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul, coeff_X_pow_mul', ite_eq_right this.not_ge]

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ842AE.ABC_Zero_Root
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# p-th powers from a frame of derivations

Purely algebraic input for the Frobenius root step (§3 high-index projection).
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Zero

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
local notation "R" => MvPolynomial σ K

/-- Criterion for a polynomial to be a p-th power. -/
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : R) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply RingHom.mem_range (f := frobenius R p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => MvPolynomial.coeff (m - Finsupp.single i 1) q) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      MvPolynomial.coeff_zero, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩

/-- Over a perfect field of positive characteristic, a polynomial killed
by derivations framing the tangent space at zero is a p-th power. -/
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K R R)
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : R) (h : ∀ i : σ, D i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : R) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ842AE.ABC_Zero_Tangent
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant tangent derivations

For the §3 projection lemma. The key identity is that iterating a
tangent vector field `p` times gives the tangent vector field in the
next slot. We derive this from the formula for multiplication by `p`,
using forward differences.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

variable (p) in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f

section
variable [DecidableEq σ]

omit [Fact p.Prime] in
private lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl

private lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  ext j m
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]

/-- Expansion of a translation in a single slot.
We preimage a suitable superset of the increment support under `Finsupp.single`. -/
private lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]

end

variable (p) [CharP R p]

/-- Iterating `p` times advances by one slot. -/
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  -- Evaluate at generic point, allowing a formal indeterminate for the increment.
  let A := WP σ s R
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h

variable [NeZero s]

theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl

/-- The base tangent derivations suffice to detect p-th powers. -/
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, coeff_X, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Tangent
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Zero MvPolynomial

variable {σ R : Type*} [CommRing R] {s : ℕ}

variable (p : ℕ) [Fact p.Prime]

lemma D_X_self (i : σ) (j : Fin s) :
    D (R := R) p i j (X (i, j)) = 1 := by
  classical
  rw [D_X p _ _ _ _ le_rfl, ite_eq_left rfl]

lemma D_X_zero (i i' : σ) (j j' : Fin s) (hle : j' ≤ j) (hne : (i', j') ≠ (i, j)) :
    D (R := R) p i j (X (i', j')) = 0 := by
  classical
  rw [D_X p _ _ _ _ hle, ite_eq_right hne]

/-- Iterated Leibniz rule with one linear factor. -/
lemma iterate_mul_linear {A : Type*} [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (f g : A) (hg : δ (δ g) = 0) (n : ℕ) :
    δ^[n + 1] (f * g) = δ^[n + 1] f * g + (n + 1) * (δ^[n] f * δ g) := by
  induction n with
  | zero =>
    simp [δ.leibniz, add_comm, mul_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ (n + 1) f,
      ← Nat.cast_add_one, ← nsmul_eq_mul, map_add, map_nsmul, nsmul_eq_mul]
    rw [δ.leibniz, δ.leibniz, hg, ← Function.iterate_succ_apply' δ n f]
    simp only [smul_eq_mul]
    ring

lemma iterate_D_mul_X (i : σ) (j : Fin s) (f : WP σ s R) (n : ℕ) :
    (D p i j)^[n + 1] (f * X (i, j)) =
      (D p i j)^[n + 1] f * X (i, j) + (n + 1 : WP σ s R) * (D p i j)^[n] f := by
  rw [iterate_mul_linear (hg := by simp [D_X_self]), D_X_self, mul_one]

/-- Endpoint counterpart of `ABC.Zero.iterate_D`. -/
lemma iterate_D_last [CharP R p] (i : σ) (j : Fin s) (hj : j.val + 1 = s)
    (f : WP σ s R) :
    (D p i j)^[p] f = 0 := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out (p := p.Prime)).ne_zero
  change p = n + 1 at hn
  suffices (D p i j)^[n + 1] f = 0 by rwa [← hn] at this
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : D p i j (C a) = 0 := (D p i j).map_algebraMap a
    rw [Function.iterate_succ_apply, h, iterate_map_zero]
  | add f g hf hg => rw [iterate_map_add, hf, hg, add_zero]
  | mul_X f k hf =>
    obtain ⟨i', j'⟩ := k
    have he : D (R := R) p i j (D p i j (X (i', j'))) = 0 := by
      rw [D_X p i i' j j' (by omega)]
      split <;> simp
    rw [iterate_mul_linear _ _ _ he, hf, ← Nat.cast_add_one, ← hn,
      CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

end OAI.NumberTheory.ABC.Effective.Line
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Basic
attribute [-instance] _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic valuations

A wrapper for Mathlib valuations with values in a linearly ordered additive group
adjoined a **bottom** element. Larger values mean larger norms.

* Use `v x : WithBot Γ` in estimates with possibly-zero elements.
* For nonzero elements prefer `v.value x : Γ` (zero if `v x = ⊥`).
* `[v.Faithful]`: kernel zero.
* `[v.Trivial k]`: trivial on coefficient field.
* `v.map` postcomposes with an ordered hom.
* `v.comap` precomposes with a ring hom.
* `v.toValuation` gives access to Mathlib's multiplicative API.
-/

section

namespace OAI.RingTheory

open WithZero

noncomputable section

variable {A B C k Γ Δ Ω : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  [AddCommGroup Ω] [LinearOrder Ω] [IsOrderedAddMonoid Ω]

namespace LogValuation

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}

/-! ## Basic rules -/

protected theorem map_sub (x y : A) : v (x - y) ≤ max (v x) (v y) :=
  v.toValuation.map_sub _ _

theorem map_add_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x + y) ≤ b :=
  v.toValuation.map_add_le hx hy

theorem map_sub_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x - y) ≤ b :=
  v.toValuation.map_sub_le hx hy

/-! ## Group-valued interface -/

/-- Rewrite a nonzero input's value as an expression in the ordered group.
Use `v.eq_value` when `v` has faithful values and a nonzero proof is available. -/
theorem eq_value_of_ne_bot (h : v x ≠ ⊥) : v x = v.value x := by
  unfold value
  generalize v x = y at *
  cases y <;> simp_all

theorem le_value (x : A) : v x ≤ v.value x := by
  by_cases h : v x = ⊥
  · rw [h]; exact bot_le
  exact (v.eq_value_of_ne_bot h).le

theorem value_eq (h : v x = g) : v.value x = g := by
  unfold value
  rw [h]
  exact WithBot.unbotD_coe _ _

@[simp] theorem value_one : v.value 1 = 0 := v.value_eq v.map_one

/-! ## Scalar field, functoriality, and order -/

end LogValuation

end

end OAI.RingTheory
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_FrobeniusExtraction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Greedy Frobenius extraction

`greedy` constructs a Frobenius power by cheap operations that also
avoid losing much in **one chosen log valuation** (kernel allowed).
This serves both as

* a way of dropping a level in the valued zero estimate;
* a way of restoring the degree without losing nonvanishing.

This replaces uses of Lemma `lem:frob-coeff`. We need only a suitable
extraction, not a reconstruction as a sum of terms.

Each step applies

`f ↦ D^[p-1](f X^a)`,   `0 ≤ a ≤ p-1`,

where `X` is a slot variable and `D` the corresponding invariant tangent.
It removes dependence in the sense of killing that tangent: `D^p`
is the tangent on the next level, which we have arranged to kill
the input; also it kills `X`. At the end, `ABC.Zero.root_of_D` yields
a Frobenius root.

To choose `a`, use
`(n+1)D^[n](g) = D^[n+1](g X) - D^[n+1](g) X`.
Take either `g X` or `g` as next input.

The sequence of operations is recorded as `Reach`; in particular it
will bound the cost in a **second** log valuation.
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt OAI.RingTheory MvPolynomial

variable {σ K Γ : Type} [Field K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {p s : ℕ} [Fact p.Prime]

local notation "S" => WP σ s K

section
private lemma iter_degree {f : S} {d : ℝ} (h : Deg (wt p) d f)
    (i : σ) (j : Fin s) (n : ℕ) :
    Deg (wt p) (d - n * (p : ℝ) ^ j.val) ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i j

theorem Reach.degree {c : ℕ} {f g : S} (r : Reach p c f g)
    {d : ℝ} (h : Deg (wt p) d f) : Deg (wt p) d g := by
  induction r with
  | refl => exact h
  | trans _ _ u v => exact v (u h)
  | op f i j n a ha =>
    rw [← add_sub_cancel_right d (n * (p : ℝ) ^ j.val)]
    exact iter_degree (h.mul (((Deg.X le_rfl).pow a).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (wt_nonneg p _)))) i j n

variable (p) [CharP K p]

private lemma v_cast (v : LogValuation S Γ) (m : ℕ) (hm : 0 < m) (h : m < p) :
    v (m : S) = 0 := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  have h0 : (m : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact fun hd => h.not_ge (Nat.le_of_dvd hm hd)
  have he : (m : S) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_succ, Nat.sub_add_cancel hp.le, ← frobenius_def, map_natCast, one_mul]
  change v.toValuation (m : S) = 1
  have he' : v.toValuation (m : S) ^ (p - 1) = 1 := by rw [← map_pow, he, map_one]
  exact (pow_eq_one_iff.mp he').resolve_right (by omega)

private lemma choose_power (i : σ) (j : Fin s) (v : LogValuation S Γ) {t : WithBot Γ}
    (ht : 0 ≤ t) (hx : v (X (i, j)) ≤ t) (f : S) (n : ℕ) (hn : n < p) :
    ∃ a ≤ n, v f ≤ v ((D p i j)^[n] (f * X (i, j) ^ a)) + n • t := by
  let δ := D (R := K) p i j
  let x : S := X (i, j)
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih (by omega)
    let g := f * x ^ a
    have eq : ((n + 1 : ℕ) : S) * δ^[n] g =
        δ^[n + 1] (g * x) - δ^[n + 1] g * x := by
      rw [eq_sub_iff_add_eq, add_comm, Nat.cast_add_one]
      exact (iterate_D_mul_X p i j g n).symm
    have h' := v.map_sub (δ^[n + 1] (g * x)) (δ^[n + 1] g * x)
    rw [← eq, v.map_mul, v_cast p v _ (by omega) hn, zero_add, v.map_mul] at h'
    rcases le_max_iff.mp h' with h' | h'
    · refine ⟨a + 1, Nat.succ_le_succ ha, ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact h.trans (add_le_add h' (nsmul_le_nsmul_left ht (Nat.le_succ n)))
    · refine ⟨a, ha.trans (Nat.le_succ n), ?_⟩
      rw [succ_nsmul', ← add_assoc]
      exact h.trans (add_le_add_left (h'.trans (add_le_add_right hx _)) _)

end

private lemma chain {x y z t : WithBot Γ} {a b : ℕ}
    (hx : x ≤ y + a • t) (hy : y ≤ z + b • t) : x ≤ z + (a + b) • t := by
  rw [add_comm a b, add_smul, ← add_assoc]
  exact hx.trans (add_le_add_left hy _)

variable (p)

private lemma kept_mult {g : S} (a : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' (g * X (i, j) ^ a) = 0 := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, D_X_zero p _ _ _ _ hle hne, hz]
  simp only [smul_zero, add_zero]

private lemma kept {g : S} (a n : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' ((D p i j)^[n] (g * X (i, j) ^ a)) = 0 := by
  rw [(commute_D p _ _ _ _).iterate_right, kept_mult p _ hle hne hz, iterate_map_zero]

variable [CharP K p]

private lemma removed {g : S} (a : ℕ) (i : σ) (j : Fin s) (h : Killed p (j.val + 1) g) :
    D p i j ((D p i j)^[p - 1] (g * X (i, j) ^ a)) = 0 := by
  rw [← Function.iterate_succ_apply' (D p i j) (p - 1),
    show (p - 1).succ = p from Nat.sub_add_cancel (Fact.out (p := p.Prime)).pos]
  by_cases hj : j.val + 1 < s
  · let k : Fin s := ⟨_, hj⟩
    have hlt : j < k := Nat.lt_succ_self _
    rw [iterate_D p i j k rfl]
    exact kept_mult p _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (h i k rfl)
  · exact iterate_D_last p i j (by omega) _

variable (v : LogValuation (WP σ s K) Γ) {t : WithBot Γ}
variable (ht : 0 ≤ t) (hx : ∀ j : σ × Fin s, v (X j) ≤ p ^ j.2.val • t)
include ht hx

private lemma layer (f : S) (j : Fin s) (hf : Killed p (j.val + 1) f) (I : Finset σ) :
    ∃ g,
      (Reach p (I.card * ((p - 1) * p ^ j.val)) f g) ∧
      v f ≤ v g + (I.card * ((p - 1) * p ^ j.val)) • t ∧
      Killed p (j.val + 1) g ∧
      ∀ i ∈ I, D p i j g = 0 := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨f, .refl _ _, by simp, hf, by simp⟩
  | @cons i I hi ih =>
    obtain ⟨g, r, hfg, kg, hg⟩ := ih
    obtain ⟨a, ha, hv⟩ := choose_power p i j v (nsmul_nonneg ht _) (hx (i, j)) g
      (p - 1) (Nat.sub_lt (Fact.out (p := p.Prime)).pos (by decide))
    rw [Finset.card_cons, add_mul, one_mul]
    refine ⟨_, r.trans (.op g i j _ a ha), ?_, ?_, ?_⟩
    · apply chain hfg
      rw [mul_smul]
      exact hv
    · intro i' j' hj
      have hlt : j < j' := by omega
      exact kept p _ _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (kg i' j' hj)
    · intro i' hi'
      rcases Finset.mem_cons.mp hi' with (rfl | h)
      · exact removed p _ _ _ kg
      · have hne : i ≠ i' := by rintro rfl; contradiction
        exact kept p _ _ le_rfl (fun e => hne (Prod.ext_iff.mp e).1) (hg i' h)

variable [Fintype σ] [PerfectRing K p] [NeZero s]

/-- Cheap extraction preserving one large valuation. -/
theorem greedy (k : ℕ) (hk : k ≤ s) (f : S)
    (hf : ∀ i (j : Fin s), j.val = k → D p i j f = 0) :
    ∃ g, Reach p (Fintype.card σ * p ^ k) f (g ^ p) ∧
      v f ≤ v (g ^ p) + (Fintype.card σ * p ^ k) • t := by
  induction k generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ := root_of_D p f (fun i => hf i 0 rfl)
    exact ⟨g, .refl _ _, le_add_of_nonneg_right (nsmul_nonneg ht _)⟩
  | succ k ih =>
    let j : Fin s := ⟨k, hk⟩
    obtain ⟨f', r, h, -, kd⟩ := layer p v ht hx f j hf Finset.univ
    obtain ⟨g, r', h'⟩ := ih (by omega) f' fun i j' hj => by
      rw [show j' = j from Fin.ext hj]
      exact kd i (Finset.mem_univ i)
    have eq : p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := by
      nth_rw 2 [← one_mul (p ^ k)]
      rw [← add_mul, Nat.sub_add_cancel (show 1 ≤ p from (Fact.out (p := p.Prime)).pos), pow_succ']
    rw [eq, mul_add]
    exact ⟨g, r.trans r', chain h h'⟩

end OAI.NumberTheory.ABC.Effective.Line.Root
end
end

section
-- module Solutions.OAIQ842AE.ABC_Witt_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further weight bounds

Weighted bounds for determinants, extracting p-th roots, and
restricting to base slots when degree is small. For §3.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}

section
variable [Fact p.Prime] [CharP R p] [IsDomain R]

theorem smul_mem_support_frobenius {m : σ →₀ ℕ} :
    p • m ∈ (f ^ p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand, mem_support_iff, coeff_map,
    coeff_expand_smul _ hp, frobenius_def, pow_ne_zero_iff hp, mem_support_iff]

theorem Deg.of_frobenius (hf : Deg w (p * d) (f ^ p)) : Deg w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)

theorem Low.of_frobenius (hf : Low w (p * d) (f ^ p)) : Low w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)

end

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Trivial
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trivial valuation

`LogValuation.trivialValuation A Γ` for a domain `A`, and criterion for a valuation on
a field to be trivial.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A k Γ : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Trivial

open WithZero

variable [IsDomain A]

theorem trivialValuation_apply_of_ne_zero {x : A} (hx : x ≠ 0) : trivialValuation A Γ x = 0 := by
  classical
  exact (Valuation.one_apply_eq_one_iff (Γ₀ := Γᵐ⁰)).mpr hx

@[simp] theorem trivialValuation_value (x : A) : (trivialValuation A Γ).value x = 0 := by
  by_cases hx : x = 0
  · rw [hx, value_zero]
  exact value_eq _ (trivialValuation_apply_of_ne_zero hx)

@[simp] theorem trivialValuation_nonpos (x : A) : trivialValuation A Γ x ≤ 0 := by
  simpa using (trivialValuation A Γ).le_value x

end Trivial

end

end OAI.RingTheory.LogValuation
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_DegreeRestoration
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree restoration

Finish the last part of Proposition `prop:line`. Assume an auxiliary
polynomial good in every direction and nonvanishing at target `x`,
but at degree multiplied by `p^n`.

Use greedy extraction (`FrobeniusExtraction`, same as for the valued zero
estimate) repeatedly, each time:

* paying directional loss for differentiation weight up to `2*p^s`,
  by seed stability,
* then taking a Frobenius root.

Greedy choice uses the (semi-)valuation recording vanishing at `x`;
thus each step preserves nonvanishing. Total extra loss at final degree
is at most `4*p^(s - 1)`.
-/

namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Zero ABC.Witt ABC.Count ABC.Vanishing OAI.RingTheory

section
variable {K ι : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {ε d L : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (Witt.W p s K)}
variable {f g : WP (Fin 2) s K}

private lemma Loss.of_frobenius (h : Loss p ε (p * d) (p * L) c (f ^ p)) :
    Loss p ε d L c f := by
  intro i
  have hi := h i
  rw [map_pow] at hi
  constructor
  · apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ)]
    exact hi.1
  · intro e he hep
    apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ), mul_left_comm (p : ℝ) _ L, ← map_pow]
    exact hi.2 e he hep

variable (hc : ∀ i, ∃ a : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * a = 1)
include hc

private lemma Loss.iter_tangent (h : Loss p ε d L c f) (i : Fin 2) (j : Fin s) (n : ℕ) :
    Loss p ε d (L + n * (p : ℝ) ^ j.val) c ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Function.iterate_succ_apply', D_apply]
    simpa only [Finsupp.weight_single, one_smul, wt] using
      ih.invDeriv hc (Finsupp.single (i, j) 1)

private lemma Loss.reach {m : ℕ} (r : Root.Reach p m f g) (h : Loss p ε d L c f) :
    Loss p ε d (L + m) c g := by
  induction r generalizing L with
  | refl => exact h.mono (le_add_of_nonneg_right (by positivity))
  | trans _ _ u v =>
    rw [Nat.cast_add, ← add_assoc]
    exact v (u h)
  | op f i j n a _ =>
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (h.mul_right _).iter_tangent hc i j n

variable [PerfectRing K p] {x : Fin 2 → Witt.W p s K}

private lemma step
    (hd : Deg (wt p) (p * d) f)
    (hf : Loss p ε (p * d) (p * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  obtain ⟨g, r, hv⟩ := Root.greedy p
    ((LogValuation.trivialValuation K ℤ).comap (waeval x).toRingHom) (t := 0) le_rfl (by simp)
    s le_rfl f (by intro i j hj; omega)
  refine ⟨g, (r.degree hd).of_frobenius, ?_, ?_⟩
  · apply Loss.of_frobenius
    refine (hf.reach hc r).mono ?_
    rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hs : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos s)]
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]
  · simp only [LogValuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      smul_zero, add_zero] at hv
    intro h
    rw [map_pow, h, zero_pow (Fact.out (p := p.Prime)).ne_zero, LogValuation.map_zero,
      LogValuation.trivialValuation_apply_of_ne_zero hx] at hv
    exact (WithBot.bot_lt_coe (0 : ℤ)).not_ge hv

private lemma descend (n : ℕ)
    (hd : Deg (wt p) ((p : ℝ) ^ n * d) f)
    (hf : Loss p ε ((p : ℝ) ^ n * d) ((p : ℝ) ^ n * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hd hf
    rw [one_mul] at hf
    exact ⟨f, hd, hf, hx⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hd hf
    rw [mul_assoc _ _ L] at hf
    obtain ⟨_, hd', hf', hx'⟩ := step hc hd hf hx
    exact ih hd' hf' hx'

end

theorem restore : Restore := by
  intro K ι _ p s _ _ _ _ ε T h c hc n f hd hf x hx
  obtain ⟨g, hd', hg, hx'⟩ := descend hc n hd
    (hf.mono (le_add_of_nonneg_right (by positivity))) hx
  refine ⟨g, ⟨hd', fun i => end_loss (hg i) (by positivity) ?_⟩, hx'⟩
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]

end OAI.NumberTheory.ABC.Effective.Line
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Denominator
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Division closure for directional losses

In `Division.specialization` the key condition on the space is closure
under division by L and multiplication by Y. Here we check the
arithmetic for this operation: after pullback the linear factor has
lowest X-weight 0, including after substituting powers. So dividing
doesn't cost directional vanishing order.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Specialize

open ABC.Witt MvPolynomial ABC.Count ABC.Vanishing
variable {K : Type} [Field K]

/-! ## Weight calculus -/

section
variable {σ : Type} {w : σ → ℝ} {B d : ℝ}
variable {g h l : MvPolynomial σ K}

/-- Multiplication by a polynomial with initial weight d increases lowest
weight by at most d. -/
lemma low_factor (hl : Homog w d l) (hne : l ≠ 0) (hh : High w d (h - l))
    (hg : Low w B (h * g)) :
    Low w (B - d) g := by
  intro i hi
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (Finsupp.weight w) ⟨i, hi⟩
  let m := Finsupp.weight w j
  let f := keep (fun k => Finsupp.weight w k = m) g
  have hf : Homog w m f := onSupp_keep _ g
  have hfne : f ≠ 0 := support_nonempty.mp ⟨j, mem_support_keep.mpr ⟨hj, rfl⟩⟩

  have hlf : Low w m g := hmin
  have high : High w m (g - f) := by
    intro k hk
    exact lt_of_le_of_ne (hlf.sub hf.low k hk) (Ne.symm (onSupp_sub_keep _ g k hk))
  apply le_trans _ (hlf i hi)
  rw [sub_le_iff_le_add']
  by_contra! hbound
  have hlhigh : High w (d + m) (l * f) := by
    rw [show l * f = h * g - (h - l) * g - l * (g - f) by ring]
    exact ((hg.high hbound).sub (hh.mul_low hlf)).sub (hl.low.mul_high high)
  exact mul_ne_zero hne hfne (hlhigh.eq_zero (hl.mul hf).deg)

lemma homog_factor (hl : Homog w d l) (hne : l ≠ 0)
    (hg : Homog w B (l * g)) : Homog w (B - d) g := by
  have low := low_factor hl hne (by simp) hg.low
  have neg := low_factor (hl.scaled (-1)) hne (by simp) (hg.scaled (-1)).low
  refine Homog.of ?_ low
  intro k hk
  have le := neg k hk
  simp only [ABC.Witt.weight_smul] at le
  linarith

end

/-! ## The linear factor -/

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

local notation "x" => (X (0,0) : WP (Fin 2) s K)
local notation "y" => (X (1,0) : WP (Fin 2) s K)

omit [Fact p.Prime] in
lemma homo_step {B : ℝ} {a : K} {g : WP (Fin 2) s K}
    (hg : Homog (wt p) B ((x - C a * y) * g)) :
    Homog (wt p) B (y * g) := by
  have hx : Homog (wt p) 1 x := Homog.X (by simp [wt])
  have hy : Homog (wt p) 1 y := Homog.X (by simp [wt])
  have hne : x - C a * y ≠ 0 := by
    intro eq
    apply_fun aeval (fun i => if i.1 = 0 then (1 : K) else 0) at eq
    simp at eq
  simpa using hy.mul (homog_factor (hx.sub (hy.C_mul a)) hne hg)


variable {a : K} {c : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}

lemma denominator (e : ℕ) :
    powX p e (pull c (x - C a * y)) =
      C (W.base (c 0 0) - a * W.base (c 1 0)) * x ^ e +
      C (W.base (c 0 1) - a * W.base (c 1 1)) * y := by
  rw [powX, waeval_pull, map_sub, map_mul, waeval_C, waeval_X, waeval_X]
  dsimp only
  rw [← W.base_apply, ← W.base_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
    W.base_map, base_wx, algebraMap_eq, map_sub]
  ring

lemma loss_step_aux {e : ℕ} (he : 0 < e)
    (ha : W.base (c 0 1) - a * W.base (c 1 1) ≠ 0)
    {w : Fin 2 × Fin s → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : 0 < w (0, 0)) (hy : w (1, 0) = 0)
    {g : WP (Fin 2) s K} {B : ℝ}
    (hg : Low w B (powX p e (pull c ((x - C a * y) * g)))) :
    Low w B (powX p e (pull c (y * g))) := by
  rw [map_mul, map_mul, denominator] at hg
  have hl : Homog w 0 (C (W.base (c 0 1) - a * W.base (c 1 1)) * y) :=
    (Homog.X hy).C_mul _
  rw [map_mul, map_mul]
  refine Low.mul_left ?_ hw
  rw [← sub_zero B]
  refine low_factor hl (mul_ne_zero (C_ne_zero.mpr ha) (X_ne_zero _)) ?_ hg
  rw [add_sub_cancel_right]
  have hxpow : High w 0 (x ^ e) := by simpa using (High.X (R := K) hx).pow he
  exact hxpow.C_mul _

lemma loss_step {ι : Type}
    {c : ι → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
    (ha : ∀ i, W.base (c i 0 1) - a * W.base (c i 1 1) ≠ 0)
    {g : WP (Fin 2) s K} {ε D L : ℝ}
    (hg : Loss p ε D L c ((x - C a * y) * g)) :
    Loss p ε D L c (y * g) := by
  intro i
  constructor
  · rw [← powX_one (p := p) (pull (c i) _)]
    refine loss_step_aux Nat.one_pos (ha i) xWt_nonneg
      (by simp [xWt, wt]) (by simp [xWt]) ?_
    rw [powX_one]
    exact (hg i).1
  · intro e he hep
    exact loss_step_aux he (ha i) xBase_nonneg (by simp [xBase]) (by simp [xBase])
      ((hg i).2 _ he hep)

end OAI.NumberTheory.ABC.Effective.Line.Specialize
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Gauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.RingTheory.LogValuation.trivialValuation_nonpos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weighted Gauss valuations

For a log valuation `v`, `v.gauss g` is its Gauss extension to polynomials,
assigning weight `g` to the variable. `v.mvGauss g` does the same for
multivariate polynomials. More generally, `v.monoidGauss w` concerns an additive
monoid algebra (with `UniqueSums`) with weights given by an additive map.
Weights are group-valued; the coefficient-ring valuation need not be faithful.

For the univariate and multivariate versions we express the universal property:
this is the **greatest** valuation bounded by `v` on coefficients and by
the given weights on variables (`le_gauss_iff`, `le_mvGauss_iff`).

The `UniqueSums` strategy is analogous to Mathlib's
`Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors`.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B k M Γ Δ : Type*}
  [CommRing A] [CommRing B] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (v : LogValuation A Γ) {b : WithBot Γ}

section Monoid

open AddMonoidAlgebra

variable [AddCommMonoid M] (w : M →+ Γ)

open MonoidGauss

variable [UniqueSums M] {p : AddMonoidAlgebra A M}

theorem exists_eq_monoidGauss (p : AddMonoidAlgebra A M) :
    ∃ i, v (p.coeff i) + ↑(w i) = v.monoidGauss w p := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  obtain ⟨i, _, h⟩ := v.exists_mem_eq_monoidGauss w hp
  exact ⟨i, h⟩

end Monoid

section MvPolynomial

open MvPolynomial

variable {σ : Type*} (g : σ → Γ) {p : MvPolynomial σ A}

theorem exists_eq_mvGauss (p : MvPolynomial σ A) :
    ∃ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_eq_monoidGauss (Finsupp.weight g) p

end MvPolynomial

end

end OAI.RingTheory.LogValuation
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_DerivativeEstimate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.RingTheory.LogValuation.trivialValuation_nonpos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial Filter Gauss

section

variable {σ K Γ : Type} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime]
variable {t : Γ}

private lemma weight_bound {T P w : ℕ} (ht : 0 < t) {a : WithBot Γ}
    (ha : a ≤ ↑((T * P) • t))
    (h : 0 ≤ a + ↑(-(w • (T + 1) • t)) + ↑(P • t)) :
    w ≤ P ∧ 0 ≤ a + ↑(P • t) := by
  constructor
  · replace h := h.trans (add_le_add (add_le_add ha le_rfl) le_rfl)
    rw [add_right_comm, ← WithBot.coe_add, ← WithBot.coe_add,
      ← WithBot.coe_zero, WithBot.coe_le_coe, ← sub_eq_add_neg, sub_nonneg] at h
    rw [smul_comm w, mul_smul, ← succ_nsmul,
      nsmul_le_nsmul_iff_right (Nat.succ_ne_zero T), nsmul_le_nsmul_iff_left ht] at h
    exact h
  · refine h.trans (add_le_add (add_le_of_nonpos_right ?_) le_rfl)
    rw [← WithBot.coe_zero, WithBot.coe_le_coe, Left.neg_nonpos_iff]
    exact nsmul_nonneg (nsmul_nonneg ht.le _) _

end

/-- Large invariant derivative via the valued estimate. -/
theorem derivativeBound (h : Valued.Estimate) (σ : Type) [Fintype σ]
    (s T : ℕ) [NeZero s] : ∀ᶠ p in atTop, DerivativeBound σ s T p := by
  let k : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos _) Nat.one_pos⟩
  refine (h σ s (T + 1) T k).mono ?_
  intro p hp _ K _ _ _ Γ _ _ _ t ht v hv hX f hf hd
  let P := p ^ (s - 1)
  have hμ : 0 ≤ μ p v ((T + 1) • t) s f + ↑(P • t) := by
    rw [WithBot.coe_nsmul]
    exact (le_max_left _ _).trans (hp (data p (T + 1) v hv ht.le hX) hf hd)
  obtain ⟨m, he⟩ := v.exists_eq_mvGauss (radius p ((T + 1) • t) s) (_root_.OAI.NumberTheory.ABC.Effective.Line.Gauss.translate p f)
  change v (coeff m (_root_.OAI.NumberTheory.ABC.Effective.Line.Gauss.translate p f)) + _ = _ at he
  rw [μ, LogValuation.comap_apply, ← he, weight_radius, coeff_translate] at hμ
  have hdeg : Deg (wt p) (T * P : ℕ) (invDeriv p m f) := by
    rw [Nat.cast_mul, show (P : ℝ) = (p : ℝ) ^ (s - 1) by simp [P]]
    exact degree_invDeriv p hd m
  obtain ⟨hm, hb⟩ := weight_bound ht (val_le_of_degree p v hv ht.le hX hdeg) hμ
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat] at hm
  exact ⟨m, by simpa [P] using hm, hb⟩

end OAI.NumberTheory.ABC.Effective.Line
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Division
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Division at an admissible ratio

The projective-line algebra for specialising an identity obtained over
generic bases (compare `prop:line` in the paper).

Let X,Y be the base variables, L = X − aY where a = x/y is the target ratio.
Suppose a homogeneous space V meets the following conditions:

* division closure: Lf ∈ V ⟹ Yf ∈ V;
* the base module K[X,Y] V contains a nonzero element of K[X,Y].

Then V has an element nonvanishing at the target. Indeed, if not,
every element of the base module vanishes under scaled evaluation
at the target, so a base element vanishes on L = 0. But the base
module has the division closure too (proof by grading) and the
division operation preserves baseness, so we could keep lowering
the X-degree.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Division

open ABC.Witt MvPolynomial
variable {K σ : Type*} [Field K]

/-! ## Expressions in a module extended by two multipliers -/

variable {L Y f g : MvPolynomial σ K} {V : Submodule K (MvPolynomial σ K)}

lemma Expands.single (hf : f ∈ V) : Expands L Y V f := by
  simpa using node (L := L) (Y := Y) hf zero zero

lemma Expands.mul_L (hf : Expands L Y V f) : Expands L Y V (L * f) := by
  simpa using node V.zero_mem hf zero

lemma Expands.mul_Y (hf : Expands L Y V f) : Expands L Y V (Y * f) := by
  simpa using node V.zero_mem zero hf

lemma Expands.add (hf : Expands L Y V f) (hg : Expands L Y V g) :
    Expands L Y V (f + g) := by
  induction hf generalizing g with
  | zero => simpa
  | node hv h₁ h₂ ih₁ ih₂ =>
    cases hg with
    | zero => simpa using node hv h₁ h₂
    | node hv' h₁' h₂' =>
      convert node (V.add_mem hv hv') (ih₁ h₁') (ih₂ h₂') using 1
      all_goals try with_reducible_and_instances rfl
      ring

lemma Expands.smul (hf : Expands L Y V f) (a : K) :
    Expands L Y V (a • f) := by
  induction hf with
  | zero => simpa using (zero (L := L) (Y := Y) (V := V))
  | node hv _ _ ih₁ ih₂ =>
    rw [smul_add, smul_add, ← mul_smul_comm, ← mul_smul_comm]
    exact node (V.smul_mem a hv) ih₁ ih₂

/-! ## Division of expressions -/

section
variable {w : σ → ℝ} {B : ℝ}

lemma Expands.low (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f)
    (hw : ∀ i, 0 ≤ w i) : Low w B f := by
  induction hf with
  | zero => exact Low.zero
  | node h _ _ ih₁ ih₂ =>
    exact ((hv _ h).low.add (ih₁.mul_left hw)).add (ih₂.mul_left hw)

/-- Evaluate at L = 0 (substitution s). At a node v + L*e + Y*k, vanishing
after substitution implies vanishing of each summand. Use division
closure on v and recursion on k. -/
lemma Expands.divide (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ g, L * g ∈ V → Y * g ∈ V)
    (s : σ → MvPolynomial σ K) (hs : ∀ i, Homog w (w i) (s i))
    (hY : aeval s Y ≠ 0) (hYpos : High w 0 (aeval s Y))
    (hL : aeval s L = 0)
    (hker : ∀ g, aeval s g = 0 → L ∣ g)
    (h : aeval s f = 0) :
    ∃ g, L * g = Y * f ∧ Expands L Y V g := by
  induction hf with
  | zero => exact ⟨0, by simp, zero⟩
  | @node v e k hv' he hk _ ih =>
    rw [map_add, map_add, map_mul, map_mul, hL, zero_mul, add_zero] at h
    have hv0 : aeval s v = 0 := by
      have hvdeg := (hv _ hv').deg.aeval (fun i => (hs i).deg)
      have hkhigh := hYpos.mul_low ((hk.low hv hw).aeval (fun i => (hs i).low))
      apply High.eq_zero _ hvdeg
      rw [eq_neg_of_add_eq_zero_left h]
      simpa using hkhigh.neg
    rw [hv0, zero_add] at h
    obtain ⟨v', hv'eq⟩ := hker v hv0
    obtain ⟨k', hk'eq, hk'⟩ := ih ((mul_eq_zero.mp h).resolve_left hY)
    refine ⟨Y * v' + Y * e + Y * k', ?_, ?_⟩
    · rw [hv'eq, mul_add, mul_left_comm L Y k', hk'eq]
      ring
    · rw [hv'eq] at hv'
      exact ((single (hd _ hv')).add he.mul_Y).add hk'.mul_Y

end

/-! ## Descent -/

/-- If a base element can always be divided by L (at cost of multiplying
by Y), descent on the X-degree shows it is zero. Here 'base element'
means fixed by a suitable algebra map. -/
lemma descent {x : σ} (P : MvPolynomial σ K → Prop)
    (r : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hdeg : Y.degreeOf x < L.degreeOf x)
    (hY : Y ≠ 0) (hy : r Y = Y) (hl : r L = L)
    (hdiv : ∀ f, P f → r f = f → ∃ g, L * g = Y * f ∧ P g)
    {f : MvPolynomial σ K} (hf : P f) (h : r f = f) : f = 0 := by
  induction e : f.degreeOf x using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_contra hf0
    obtain ⟨g, hg, hgP⟩ := hdiv _ hf h
    have hne : L * g ≠ 0 := hg.symm ▸ mul_ne_zero hY hf0
    obtain ⟨hL, hg0⟩ := mul_ne_zero_iff.mp hne
    have hlt : g.degreeOf x < n := by
      apply_fun degreeOf x at hg
      rw [degreeOf_mul_eq hL hg0, degreeOf_mul_eq hY hf0, e] at hg
      omega
    have hr := congrArg r hg
    rw [map_mul, map_mul, hy, hl, h, ← hg] at hr
    exact hg0 (ih _ hlt hgP (mul_left_cancel₀ hL hr) rfl)

lemma degree_L {x y : σ} (h : x ≠ y) (a : K) :
    (X y : MvPolynomial σ K).degreeOf x < (X x - C a * X y).degreeOf x := by
  classical
  have hmem : Finsupp.single x 1 ∈ (X x - C a * X y).support := by
    have hne : Finsupp.single x 1 ≠ Finsupp.single y (1 : ℕ) := by
      intro he
      simpa [h.symm] using DFunLike.congr_fun he x
    simp [mem_support_iff, coeff_C_mul, coeff_X, Ne.symm hne]
  rw [degreeOf_X_of_ne h]
  apply Nat.succ_le_iff.mp
  simpa using monomial_le_degreeOf x hmem

/-! ## Scaling evaluation -/

lemma scale {w : σ → ℕ} {B : ℕ} (hf : Homog (fun i => (w i : ℝ)) (B : ℝ) f)
    (t : σ → K) (c : MvPolynomial σ K) :
    aeval (fun i => C (t i) * c ^ w i) f = C (aeval t f) * c ^ B := by
  rw [as_sum f, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : Finsupp.weight w m = B := Nat.cast_injective (R := ℝ) <| by
    rw [← ABC.Witt.weight_natCast]; exact hf m hm
  rw [aeval_monomial, aeval_monomial, map_mul, mul_assoc, algebraMap_eq]
  simp only [mul_pow, ← pow_mul, Finsupp.prod, Finset.prod_mul_distrib,
    map_prod, map_pow, mul_comm (w _), Finset.prod_pow_eq_pow_sum]
  rw [← he, Finsupp.weight_apply]
  rfl

lemma Expands.image_zero (hf : Expands L Y V f)
    {A : Type*} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A)
    (hv : ∀ f ∈ V, φ f = 0) : φ f = 0 := by
  induction hf with
  | zero => rw [map_zero]
  | node h _ _ ih₁ ih₂ => rw [map_add, map_add, map_mul, map_mul, hv _ h, ih₁, ih₂]; simp

/-! ## Conclusion -/

variable {i : Fin 2 → σ}

lemma Expands.rename_mul {a : K}
    (hf : Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V f)
    (q : MvPolynomial (Fin 2) K) :
    Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V (rename i q * f) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [rename_C, C_mul' (p := f)]; exact hf.smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mul_X _ j ih =>
    rw [mul_comm _ (X j), map_mul, rename_X, mul_assoc]
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
    · -- X = L + aY
      convert ih.mul_L.add (ih.mul_Y.smul a) using 1
      all_goals try with_reducible_and_instances rfl
      rw [← C_mul']
      ring
    · exact ih.mul_Y

lemma dvd_diff (s : σ → MvPolynomial σ K) (h : ∀ i, L ∣ X i - s i)
    (g : MvPolynomial σ K) : L ∣ g - aeval s g := by
  induction g using MvPolynomial.induction_on with
  | C => rw [aeval_C, algebraMap_eq, sub_self]; exact dvd_zero _
  | add _ _ ih jh => rw [map_add, add_sub_add_comm]; exact dvd_add ih jh
  | mul_X g j ih =>
    rw [map_mul, aeval_X]
    convert dvd_add (dvd_mul_of_dvd_left ih (X j)) (dvd_mul_of_dvd_right (h j) (aeval s g)) using 1
    all_goals try with_reducible_and_instances rfl
    ring

/-- Division at an admissible ratio. Here `i` indexes the two base variables.
If `V` is homogeneous and closed under a division operation at the ratio
of `t`, and its span over the base polynomial ring contains a nonzero
base polynomial, then some element of `V` is nonzero at `t`. -/
theorem specialization
    (hi : i 0 ≠ i 1) (w : σ → ℕ) (hw : ∀ j, w (i j) = 1) (t : σ → K)
    (hy : t (i 1) ≠ 0)
    {B : ℕ} (hv : ∀ f ∈ V, Homog (fun j => (w j : ℝ)) (B : ℝ) f)
    (hd : ∀ g, (X (i 0) - C (t (i 0) / t (i 1)) * X (i 1)) * g ∈ V → X (i 1) * g ∈ V)
    (hne : f ≠ 0) (hf : f ∈ (rename i).range)
    (hspan : f ∈ Submodule.span (rename (R := K) i).range (V : Set _)) :
    ∃ g ∈ V, aeval t g ≠ 0 := by
  classical
  by_contra! hall
  let a := t (i 0) / t (i 1)
  let l : MvPolynomial σ K := X (i 0) - C a * X (i 1)
  let s (j) := if j = i 0 then C a * X (i 1) else X j
  let c : MvPolynomial σ K := X (i 1) * C ((t (i 1))⁻¹)
  let u (j) := C (t j) * c ^ w j
  let r := aeval (R := K) (fun j => if j = i 0 then X j else u j)
  -- s restricts to the hyperplane l = 0; u scales the target.
  -- Factor u as specialization s after r, where r fixes the bases.
  have ux : u (i 0) = C a * X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold a c; rw [div_eq_mul_inv, map_mul]; ring
  have uy : u (i 1) = X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold c
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hy, map_one, mul_one]
  have sx : s (i 0) = C a * X (i 1) := ite_eq_left rfl
  have sy : s (i 1) = X (i 1) := ite_eq_right hi.symm
  have rx : r (X (i 0)) = X (i 0) := by unfold r; rw [aeval_X, ite_eq_left rfl]
  have ry : r (X (i 1)) = X (i 1) := by unfold r; rw [aeval_X, ite_eq_right hi.symm, uy]
  have rl : r l = l := by
    have : r (C a) = C a := r.commutes a
    unfold l; rw [map_sub, rx, map_mul, this, ry]
  have sl : aeval s l = 0 := by
    unfold l; rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, algebraMap_eq, sx, sy, sub_self]
  have comp : (aeval s).comp r = aeval u := by
    ext1 j
    unfold r; rw [AlgHom.comp_apply, aeval_X, aeval_X]
    split
    · subst j; rw [aeval_X, sx, ux]
    · unfold u c; simp only [map_mul, aeval_C, algebraMap_eq, map_pow, aeval_X, sy]
  -- Apply descent to elements of our base module fixed by r. Division
  -- works because s kills such elements: u kills the whole module.
  apply hne
  refine descent (Expands l (X (i 1)) V) r (degree_L hi a) (X_ne_zero _) ry rl ?_ ?_ ?_
  · intro g hg he
    have hs : aeval s g = 0 := by
      rw [← he, ← AlgHom.comp_apply, comp]
      exact hg.image_zero _ fun q hq => by rw [scale (hv q hq), hall q hq, map_zero, zero_mul]
    refine hg.divide hv (fun j => by positivity) hd s ?_ ?_ ?_ sl ?_ hs
    · intro j
      unfold s
      split
      · subst j
        exact (Homog.X (by simp only [hw])).C_mul a
      · exact Homog.X rfl
    · rw [aeval_X, sy]; exact X_ne_zero _
    · rw [aeval_X, sy]
      exact High.X (by simp [hw])
    · intro q hq
      rw [← sub_zero q, ← hq]
      apply dvd_diff
      intro j; unfold s
      split
      · subst j; exact dvd_refl _
      · simp
  · refine Submodule.span_induction (p := fun q _ => Expands l (X (i 1)) V q)
      (fun _ h => Expands.single h) Expands.zero
      (fun _ _ _ _ hf hg => hf.add hg) ?_ hspan
    rintro ⟨_, q, rfl⟩ _ _ h
    exact h.rename_mul q
  · have hr : r.comp (rename i) = rename i := by
      ext1 j
      rw [AlgHom.comp_apply, rename_X]
      exact Fin.cases rx (Fin.cases ry (fun k => Fin.elim0 k)) j
    obtain ⟨q, hq⟩ := hf
    change rename i q = f at hq
    rw [← hq, ← AlgHom.comp_apply, hr]

end OAI.NumberTheory.ABC.Effective.Line.Division
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_FrobeniusComparison
attribute [-instance] _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial _root_.OAI.RingTheory.LogValuation.trivialValuation_nonpos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost in a second valuation

This proves `Compare` (`FrobeniusEstimate`) by greedy extraction
(`FrobeniusExtraction`, which contains an overview). In addition to preserving one
chosen valuation as guaranteed there, bound the cost in a second valuation
using that all steps are inexpensive multiplications and differentiation.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt MvPolynomial OAI.RingTheory

section
variable {σ K Γ : Type} [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime]
    {w : LogValuation (WP σ s K) Γ} {t u : WithBot Γ}

private lemma iter_bound
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u)
    (i : σ) (j : Fin s) (n : ℕ) (f) :
    w ((D p i j)^[n] f) ≤ w f + n • (p ^ j.val • u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', succ_nsmul, ← add_assoc]
    exact (h i j _).trans (add_le_add_left ih _)

private lemma Reach.bound {c : ℕ} {f g} (r : Reach p c f g)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hx : ∀ j, w (X j) ≤ p ^ j.2.val • t)
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u) :
    w g ≤ w f + c • (t + u) := by
  induction r with
  | refl => exact le_add_of_nonneg_right (nsmul_nonneg (add_nonneg ht hu) _)
  | trans _ _ hab hbc =>
    rw [add_smul, ← add_assoc]
    exact hbc.trans (add_le_add_left hab _)
  | op f i j n a ha =>
    refine (iter_bound h i j n _).trans ?_
    rw [w.map_mul, w.map_pow, smul_add, mul_smul, mul_smul, ← add_assoc]
    refine add_le_add_left (add_le_add_right ?_ _) _
    exact (nsmul_le_nsmul_right (hx (i, j)) a).trans
      (nsmul_le_nsmul_left (nsmul_nonneg ht _) ha)

end

theorem comparison : Compare := by
  intro σ K Γ _ _ _ _ _ p s _ _ _ _ k v w t u ht hu hv hw hd f hf d hdeg
  obtain ⟨g, r, h⟩ := greedy p v ht hv k.val k.isLt.le f
    (fun i _ hj => by rw [Fin.ext hj]; exact hf i)
  refine ⟨g, (r.degree hdeg).of_frobenius, ?_, ?_⟩
  · rw [← v.map_pow]
    exact h
  · rw [← w.map_pow]
    exact r.bound ht hu hw hd

end OAI.NumberTheory.ABC.Effective.Line.Root
end

section
-- module Solutions.OAIQ842AE.LogValuation_Extension
attribute [-instance] _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending valuations

* `exists_subring_with_center` supplies a valuation with a specified center.
* `ofSubring` represents a valuation ring as a log valuation
  surjecting onto its additive value group (with bottom element).
* `LogValuation.exists_extension` extends a log valuation, with divisible group,
  to an algebraic extension of fields (keeping the same target).
-/

section

open OAI.RingTheory

variable {K L Γ Δ : Type*}
  [Field K] [Field L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

namespace OAI.RingTheory.LogValuation

section

open _root_.ValuationSubring

open IsLocalRing

/-- Existence of a valuation subring with prescribed center. -/
theorem exists_subring_with_center {A : Type*} [CommRing A] (f : A →+* K)
    (P : Ideal A) [P.IsPrime] (h : RingHom.ker f ≤ P) :
    ∃ S : ValuationSubring K, (∀ x, f x ∈ S) ∧ (∀ x, f x ∈ S.nonunits ↔ x ∈ P) := by
  have hu : ∀ y : P.primeCompl, IsUnit (f y) :=
    fun y => isUnit_iff_ne_zero.mpr fun hy => y.property (h (RingHom.mem_ker.mpr hy))
  let g : Localization.AtPrime P →+* K := IsLocalization.lift hu
  have hfg (x) : g (algebraMap A _ x) = f x := IsLocalization.lift_eq hu _
  obtain ⟨S, hg, hg'⟩ := exists_factor_valuationRing g
  let φ : Localization.AtPrime P →+* S := g.codRestrict S hg
  have hφ : IsLocalHom φ := hg'
  refine ⟨S, fun x => hfg x ▸ (hg _ : g _ ∈ S), fun x => ?_⟩
  rw [← hfg]
  change ((φ _ : S) : K) ∈ S.nonunits ↔ _
  rw [coe_mem_nonunits_iff, ← IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime P) P x]
  simp [mem_maximalIdeal]

theorem ofSubring_le_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x ≤ 0 ↔ x ∈ S := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) ≤ 1 ↔ _
  rw [← map_one e, map_le_map_iff, S.valuation_le_one_iff]

theorem ofSubring_lt_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x < 0 ↔ x ∈ S.nonunits := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) < 1 ↔ _
  rw [← map_one e, map_lt_map_iff]
  rfl

end

open Polynomial

end OAI.RingTheory.LogValuation
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_ValuativeCriterion
attribute [-instance] _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A valuative criterion for spanning by products

Abstract core of the span lemma for the effective abc paper.
If the nonempty words in generators do not span 1 over the generic
base, there is a separating log valuation. Instead of passing
to fractions in the hypothesis, we work directly with polynomial
relations. Instead of a DVR we use an arbitrary valuation
centered at zero in formal generator space (the prime cut out by
the variables), via the seed valuation API.

Once we have a relation, we also pack word lengths into a short
window as needed for Frobenius extraction later on.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Span

open OAI.RingTheory MvPolynomial

universe u
variable (B : Type*) [CommRing B]
variable {R : Type u} [CommRing R] [Algebra B R] (G : Set R)

variable {B G}

private lemma word_mem {a b : ℕ} (l : List R) (hl : ∀ y ∈ l, y ∈ G)
    (ha : a ≤ l.length) (hb : l.length ≤ b) :
    l.prod ∈ window B G a b :=
  Submodule.subset_span ⟨l, hl, ha, hb, rfl⟩

private lemma enlarge {a b c : ℕ} (h : b ≤ c) :
    window B G a b ≤ window B G a c :=
  Submodule.span_mono fun _ ⟨l, hl, ha, hb, e⟩ => ⟨l, hl, ha, hb.trans h, e⟩

private lemma mul_mem_of_word {a b : ℕ} {x y : R} {M : Submodule B R}
    (hx : x ∈ window B G a b)
    (h : ∀ l : List R, (∀ z ∈ l, z ∈ G) → a ≤ l.length → l.length ≤ b →
      l.prod * y ∈ M) :
    x * y ∈ M := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l, hl, ha, hb, rfl⟩ := hx; exact h l hl ha hb
  | zero => simp
  | add _ _ _ _ hx hx' => rw [add_mul]; exact M.add_mem hx hx'
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact M.smul_mem _ hx

/-- Evaluating any polynomial minus its constant gives a combination
of nonempty words; lengths are bounded if we fix this polynomial. -/
private lemma eval_mem (f : MvPolynomial G B) :
    ∃ d : ℕ, aeval ((↑) : G → R) f - algebraMap B R (constantCoeff f) ∈ window B G 1 d := by
  induction f using MvPolynomial.induction_on with
  | C => exact ⟨0, by simp⟩
  | add _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    use max a b
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem (enlarge (le_max_left _ _) ha) (enlarge (le_max_right _ _) hb)
  | mul_X f i hf =>
    obtain ⟨a, ha⟩ := hf
    use a + 1
    rw [map_mul, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero,
      aeval_X, ← sub_add_cancel (aeval _ f) (algebraMap B R (constantCoeff f)), add_mul]
    apply add_mem
    · apply mul_mem_of_word ha
      intro l hl _ h
      rw [mul_comm, ← List.prod_cons]
      apply word_mem
      · simpa only [List.forall_mem_cons] using And.intro i.property hl
      · simp
      · simpa using h
    · rw [← Algebra.smul_def]
      apply Submodule.smul_mem
      rw [show (i : R) = [(i : R)].prod from List.prod_singleton.symm]
      exact word_mem _ (by simp) (by simp) (by simp)

/-- Iteratively pad the shortest words by expanding one more copy
of the scalar on them. -/
private lemma pack {h : B} {d : ℕ} (hh : algebraMap B R h ∈ window B G 1 d) (a : ℕ) :
    algebraMap B R (h ^ a) ∈ window B G a (a + d) := by
  induction a with
  | zero =>
    rw [pow_zero, map_one]
    exact word_mem [] (by simp) (by simp) (by simp)
  | succ a ih =>
    rw [pow_succ, map_mul]
    apply mul_mem_of_word ih
    intro l hl ha hb
    rw [mul_comm]
    rcases ha.eq_or_lt with e|h'
    · apply mul_mem_of_word hh
      intro l' hl' ha' hb'
      rw [← List.prod_append]
      exact word_mem _ (List.forall_mem_append.mpr ⟨hl', hl⟩)
        (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega)
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (word_mem _ hl h' (by omega))

variable (B G) [IsDomain B] [IsDomain R]
variable (hit : ∀ {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation R Γ), (∀ b : B, b ≠ 0 → v (algebraMap B R b) = 0) → ∃ x ∈ G, 0 ≤ v x)
include hit

/-- If every valuation trivial on the base hits some generator at nonnegative
log value, there is a polynomial relation with nonzero constant coefficient. -/
private lemma relation :
    ∃ f : MvPolynomial G B, aeval ((↑) : G → R) f = 0 ∧ constantCoeff f ≠ 0 := by
  by_contra! fail
  let i := algebraMap R (FractionRing R)
  let j : MvPolynomial G B →+* FractionRing R := i.comp (aeval ((↑) : G → R)).toRingHom
  have ker : RingHom.ker j ≤ RingHom.ker constantCoeff := by
    intro f hf
    apply fail
    exact IsFractionRing.injective R (FractionRing R) (by rw [map_zero]; exact hf)
  have := RingHom.ker_isPrime (constantCoeff (R := B) (σ := G))
  obtain ⟨S, hS, hP⟩ := LogValuation.exists_subring_with_center _ _ ker
  let v := (LogValuation.ofSubring S).comap i
  have neg (f : MvPolynomial G B) :
      v (aeval ((↑) : G → R) f) < 0 ↔ constantCoeff f = 0 :=
    (LogValuation.ofSubring_lt_zero_iff S (j f)).trans (hP f)
  have trivial (b : B) (hb : b ≠ 0) : v (algebraMap B R b) = 0 := by
    rw [← aeval_C ((↑) : G → R)]
    refine le_antisymm ((LogValuation.ofSubring_le_zero_iff S _).mpr (hS (C b))) ?_
    rwa [← not_lt, neg, constantCoeff_C]
  obtain ⟨x, hx, hx'⟩ := hit v trivial
  apply hx'.not_gt
  simpa only [aeval_X] using (neg (X ⟨x, hx⟩)).mpr (constantCoeff_X _ _)

/-- If every valuation trivial on the base hits some generator at nonnegative
log value, then sufficiently long words span 1 over the generic base (after clearing
denominators). Here we choose lengths in a narrow window starting at a power. -/
theorem packed_of_hit {p : ℕ} (hp : 1 < p) (S : ℕ) :
    ∃ (n : ℕ) (h : B), h ≠ 0 ∧
      algebraMap B R h ∈ Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
        p ^ n ≤ l.length ∧ S * l.length ≤ (S + 1) * p ^ n ∧ x = l.prod} := by
  obtain ⟨f, hf, hne⟩ := relation B G hit
  obtain ⟨d, hd⟩ := eval_mem f
  rw [hf, zero_sub, neg_mem_iff] at hd
  let n := S * d
  have bound : S * d ≤ p ^ n := (Nat.lt_pow_self hp).le
  refine ⟨n, constantCoeff f ^ (p ^ n), pow_ne_zero _ hne, ?_⟩
  refine Submodule.span_mono ?_ (pack hd (p ^ n))
  rintro x ⟨l, hl, hlo, hhi, rfl⟩
  refine ⟨l, hl, hlo, (Nat.mul_le_mul_left S hhi).trans ?_, rfl⟩
  rw [mul_add, add_mul, one_mul]
  gcongr

end OAI.NumberTheory.ABC.Effective.Line.Span
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_SpanIdentity
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Deg.zero _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial _root_.OAI.RingTheory.LogValuation.trivialValuation_nonpos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span identity over the generic base

Proves the identity from the derivative estimate via the valuation
criterion in `ValuativeCriterion`. For each valuation we take
`t = maxᵢ p^(s - 1 - i.level) • v(Xᵢ)`,
attained at some coordinate. It is nonnegative since base variables have
value zero. We need an estimate at scale t (even when t = 0). We get
it by lexicographic extension to an infinitesimally larger scale.

## Guide

* `GenericSpan` says we can express a nonzero pure-base polynomial as a
  pure-base linear combination of nonempty products of generators.
  This is how we formulate that the products span 1 over the generic
  base (Effective abc paper, `lem:span`). We do not pass to ratios
  first: we use several Witt vectors and all their base variables,
  and no semi-invariance. In particular this saves having to lift
  generators from a slice. We also vary the generator parameters
  and build the "products of nearly equal length" maneuver into
  the statement (we can even make the lower length bound a power
  of p). We don't bound degrees of base coefficients; as in the
  paper this is a step toward a later specialization argument.
* `ValuativeCriterion` proves this kind of result from a valuation condition:
  every valuation trivial on the base hits at least one generator
  at nonnegative log value. First this forces a polynomial relation
  among the generators with nonzero constant term: otherwise 0 in
  formal generator space gives an available center for a valuation
  negative on all generators (seed `LogValuation.exists_subring_with_center`).
  We differ slightly from the paper (which works over the base
  fraction field and uses a DVR). Then expand and pack by elementary
  span inductions.
* Here we verify the valuation condition. `at_scale` finds, for
  some derivative index of weight ≤ P := p^(s−1), that the log
  valuation on the invariant derivative plus t is nonnegative;
  this suffices since in our generators we allow multiplication
  by a variable raised to precisely the exponent used in defining
  t (plus optional padding by a base monomial, invisible to v).
  To match the statement of the estimate with strict positive
  scale, we apply it to the valuation (P • v, 0) (with bottom
  mapped to bottom) with scale parameter (t, 1). Projecting to the
  first component thus gives us a result even at t = 0.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Span

open OAI.RingTheory ABC.Witt MvPolynomial

section

variable {σ : Type} {s T p : ℕ} [NeZero s]
variable {K : Type} [Field K]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Variant allowing scale zero and absorbing the factor p^(s−1)
in the formulation (useful since our value group need not be divisible). -/
private lemma at_scale (H : DerivativeBound σ s T p)
    [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {t : Γ} (ht : 0 ≤ t)
    (v : LogValuation (WP σ s K) Γ)
    (base : ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0)
    (upper : ∀ i : σ × Fin s, p ^ (s - 1 - i.2.val) • v (X i) ≤ ↑t)
    {f : WP σ s K} (hf : f ≠ 0)
    (deg : Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f) :
    ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
      0 ≤ v (invDeriv p m f) + ↑t := by
  let P := p ^ (s - 1)
  let t' : Γ ×ₗ ℤ := toLex (t, 1)
  have pos : 0 < t' := Prod.Lex.lt_iff'.mpr ⟨ht, fun _ => Int.zero_lt_one⟩
  let scale : Γ →+o Γ ×ₗ ℤ :=
    { toFun := fun x => toLex (P • x, 0)
      map_zero' := by simp
      map_add' := by intros; rw [smul_add]; rfl
      monotone' := fun _ _ h => Prod.Lex.toLex_mono ⟨nsmul_le_nsmul_right h _, le_rfl⟩ }
  let v' := v.map scale
  have base' {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v' (rename (fun i => (i, 0)) g) = 0 := by
    rw [v.map_apply, base hg, ← WithBot.coe_zero, WithBot.map_coe, map_zero, WithBot.coe_zero]
  have upper' (i : σ × Fin s) : v' (X i) ≤ ↑(p ^ i.2.val • t') := by
    have bound := upper i
    rw [v.map_apply]
    generalize v (X i) = z at bound
    cases z with
    | bot => exact bot_le
    | coe z =>
      rw [← WithBot.coe_nsmul, WithBot.coe_le_coe] at bound
      have fst : P • z ≤ p ^ i.2.val • t := by
        have e : p ^ i.2.val * p ^ (s - 1 - i.2.val) = P := by
          unfold P
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [← e, mul_smul]
        exact nsmul_le_nsmul_right bound _
      rw [WithBot.map_coe, WithBot.coe_le_coe]
      exact Prod.Lex.le_iff'.mpr ⟨fst, fun _ => nsmul_nonneg (show (0 : ℤ) ≤ 1 by decide) _⟩
  obtain ⟨m, hm, hv⟩ := H _ pos v' base' upper' _ hf deg
  refine ⟨m, hm, ?_⟩
  rw [v.map_apply] at hv
  generalize v (invDeriv p m f) = z at hv
  cases z with
  | bot => simp at hv
  | coe z =>
    rw [WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_nonneg] at hv
    have fst : 0 ≤ P • z + P • t := Prod.Lex.monotone_fst _ _ hv
    have ne : P ≠ 0 := pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero
    rw [← smul_add, nsmul_nonneg_iff ne] at fst
    rwa [← WithBot.coe_add, WithBot.coe_nonneg]

end

/-- Span identity from derivative estimate. -/
theorem identity {σ : Type} [Fintype σ] {s T p : ℕ} [NeZero s]
    (h : DerivativeBound σ s T p) : Identity σ s T p := by
  intro _ K _ _ _ y G f hf deg mem S
  have hp := (Fact.out (p := p.Prime)).one_lt
  apply Exists.elim (packed_of_hit (base σ s K) G ?_ hp S)
  · rintro n ⟨a, ha, eq⟩
    exact ⟨n, a, fun e => ha (Subtype.ext e), a.property, eq⟩
  intro Γ _ _ _ v hv
  have vb {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v (rename (fun i => (i, 0)) g) = 0 := by
    refine hv ⟨_, ⟨g, rfl⟩⟩ (fun e => hg ?_)
    exact rename_injective (fun i => (i, (0 : Fin s))) (by simp [Function.Injective])
      (by rw [map_zero]; exact congrArg Subtype.val e)
  have vy : v (X (y, 0)) = 0 := by
    simpa only [rename_X] using vb (X_ne_zero y)
  let weight (i : σ × Fin s) := p ^ (s - 1 - i.2.val) • v (X i)
  have : Nonempty (σ × Fin s) := ⟨(y, 0)⟩
  obtain ⟨j, hj⟩ := Finite.exists_max weight
  have nonneg : 0 ≤ weight j := by
    simpa only [weight, vy, smul_zero] using hj (y, 0)
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.mp
    ((show (⊥ : WithBot Γ) < 0 by simp).trans_le nonneg).ne'
  rw [← ht, WithBot.coe_nonneg] at nonneg
  rw [← ht] at hj
  obtain ⟨m, hm, ge⟩ := at_scale h nonneg v vb hj hf deg
  obtain ⟨n, hn⟩ := mem m hm j
  refine ⟨_, hn, ?_⟩
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, vy, smul_zero, zero_add, add_comm]
  rw [ht] at ge
  exact ge

end OAI.NumberTheory.ABC.Effective.Line.Span
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Specialization
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Specialize

open ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter

variable {K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ℝ} {T : ℕ}

local notation "P" => (p ^ (s - 1) : ℕ)

local notation "Base" => Span.base (Fin 2) s K
local notation "R" => WP (Fin 2) s K
local notation "Y" => (X (1, 0) : R)

variable {B D L : ℕ} {f : WP (Fin 2) s K}

omit [Fact p.Prime] in
lemma Y_base : Y ∈ Base :=
  ⟨X 1, rename_X _ _⟩

omit [Fact p.Prime] in
lemma Y_deg (r : ℕ) : Homog (wt p) r (Y^r) := by
  have h : Homog (wt p) 1 Y := Homog.X (by simp [wt])
  simpa only [mul_one] using h.pow r

lemma product {l : List R} {n : ℕ} (hn : n ≤ l.length)
    (h : ∀ g ∈ l, g ∈ forms c ε B D L) :
    l.prod ∈ forms c ε (l.length * B) (n * D) (n * L) := by
  constructor
  · clear hn n
    induction l with
    | nil =>
      rw [List.prod_nil, List.length_nil, zero_mul, Nat.cast_zero]
      exact Homog.one rfl
    | cons g l ih =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, List.length_cons, add_comm _ 1, add_mul, one_mul, Nat.cast_add]
      exact h.1.1.mul (ih h.2)
  · rw [Nat.cast_mul, Nat.cast_mul]
    exact Loss.list_prod_of_le (fun g hg => (h g hg).2) hn

/-- Pad to a common weight. -/
lemma pad {d : ℕ} (h : f ∈ forms c ε d D L) (hd : d ≤ B) :
    Y ^ B * f ∈ Submodule.span Base (forms c ε B D L : Set R) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr]
  have hm : Y ^ r * f ∈ forms c ε (d + r) D L := by
    refine ⟨?_, Loss.mul_left h.2 _⟩
    rw [Nat.cast_add, add_comm]
    exact (Y_deg r).mul h.1
  rw [pow_add, mul_assoc]
  exact Submodule.smul_mem _
    (⟨Y ^ d, pow_mem Y_base d⟩ : Base) (Submodule.subset_span hm)

omit [NeZero s] [Fact p.Prime] in
lemma slot_cast : (fun i : Fin 2 × Fin s => (slot p i : ℝ)) = wt p :=
  funext fun _ => Nat.cast_pow _ _

/-- Put the generators into an auxiliary space of degree (T+1)P,
keeping the vanishing relative to degree (T+2)P. -/
lemma generator [CharP K p]
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) ((T+2) * P) P)
    (m : Fin 2 × Fin s →₀ ℕ) (hm : Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1))
    (j : Fin 2 × Fin s) :
    ∃ n : ℕ, Y ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈
      forms c ε ((T+1) * P) ((T+2) * P) (2*P) := by
  refine ⟨Finsupp.weight (slot p) m, ?_, ?_⟩
  · have hpow : Homog (wt p) P ((X j : R) ^ (p ^ (s-1-j.2.val))) := by
      have hx : Homog (wt p) ((p : ℝ) ^ j.2.val) (X j : R) := Homog.X rfl
      have hh := hx.pow (p ^ (s-1-j.2.val))
      rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel (by omega)] at hh
      simpa only [Nat.cast_pow] using hh
    convert ((Y_deg _).mul hpow).mul (hf.1.invDeriv m) using 1
    all_goals try with_reducible_and_instances rfl
    rw [← ABC.Witt.weight_natCast, slot_cast]
    push_cast
    ring
  · exact Loss.mul_left ((hf.2.invDeriv hc m).mono (by push_cast; linarith only [hm])) _

/-- Pad an identity to degree `p^n*(T+2)P` after clearing denominators. -/
lemma exists_base [CharP K p] [PerfectRing K p]
    (hs : Span.Identity (Fin 2) s T p)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) ((T+2) * P) P) (hne : f ≠ 0) :
    ∃ (n : ℕ) (g : R), let b := p^n * ((T+2) * P)
      g ≠ 0 ∧ g ∈ Base ∧
      g ∈ Submodule.span Base (forms c ε b b (p^n * (2*P)) : Set R) := by
  obtain ⟨n, g, hg, hgbase, hgspan⟩ :=
    hs 1 _ hne (by simpa only [Nat.cast_mul, Nat.cast_pow] using hf.1.deg)
      (generator hc hf) (T+1)
  let b := p^n * ((T+2) * P)
  refine ⟨n, Y^b * g, mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hg,
    mul_mem (pow_mem Y_base _) hgbase, ?_⟩
  refine Submodule.span_induction (p := fun h _ =>
    Y^b * h ∈ Submodule.span Base (forms c ε b b (p^n * (2*P)) : Set R))
    ?_ ?_ ?_ ?_ hgspan
  · rintro _ ⟨l, hl, hlo, hhi, rfl⟩
    exact pad (product hlo hl) (by
      unfold b
      rw [← mul_assoc, mul_comm _ (T+1), ← mul_assoc, mul_comm _ (T+2)]
      exact Nat.mul_le_mul_right _ hhi)
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a _ _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

lemma nonvanishing_of_base
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0)
    (hne : f ≠ 0) (hf : f ∈ Base)
    (hspan : f ∈ Submodule.span Base (forms c ε B D L : Set R)) :
    ∃ g ∈ forms c ε B D L, waeval z g ≠ 0 := by
  refine Division.specialization (i := fun i => (i, 0)) (B := B)
    (by simp) (slot p) (by simp [slot]) _ hz ?_ ?_ hne hf hspan
  · rw [slot_cast]
    exact fun _ h => h.1
  · exact fun _ h => ⟨homo_step h.1, loss_step ha h.2⟩

lemma conclude [CharP K p] [PerfectRing K p]
    (count : AuxBound) (span : Span.Identity (Fin 2) s T p) (restore : Restore)
    (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hlog : 40 ≤ ε * Real.log s) (hs : 2 ≤ s) (hT : s^6 ≤ T)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0) :
    ∃ g, TargetGood ε (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) c g ∧ waeval z g ≠ 0 := by
  have hcast : ((T * P : ℕ) : ℝ) = T * (p : ℝ) ^ (s-1) := by simp
  obtain ⟨q, hq, hhomog, hstrong⟩ :=
    count hcast (le_trans (by norm_num) hlog) hs hT hε hε' c
  have hforms : q ∈ forms c ε (T * P) ((T+2)*P) P := by
    refine ⟨hhomog, ?_⟩
    have loss : Loss p ε (T * P : ℕ) 0 c q := fun i => start_loss (hstrong i)
    rw [add_mul, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
    simpa only [zero_add] using loss.raise hε.le (Nat.cast_nonneg P)
  obtain ⟨n, h, hne, hb, hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hnum : 12 * (s : ℝ) ≤ ε * (T+2 : ℕ) := calc
    _ ≤ (ε * (s : ℝ)) * s := mul_le_mul_of_nonneg_right
      ((by norm_num : (12 : ℝ) ≤ 40).trans (hlog.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hε.le))) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← sq]
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
        (hT.trans (Nat.le_add_right T 2))
  apply restore (n := n) hnum hc _ _ heval
  · simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hl

/-- Deduction of line nonvanishing at every allowed target. -/
theorem reduction (count : AuxBound)
    (span : ∀ s T : ℕ, ∀ [NeZero s],
      ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p)
    (restore : Restore) :
    Nonvanishing := by
  intro ε s T _ hε hε' hlog hs hT
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  filter_upwards [span s T] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact conclude count hp restore hε hε' hlog hs (by omega) hc ![x,y] hy ha

end OAI.NumberTheory.ABC.Effective.Line.Specialize
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_TangentSupport
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {a f : WP σ s K} {k : Fin s}

theorem Lower.zero : Lower (σ := σ) (K := K) p k 0 := fun _ => map_zero _

theorem Lower.one : Lower (σ := σ) (K := K) p k 1 := fun _ => Derivation.map_one_eq_zero _

theorem Lower.neg (ha : Lower p k a) : Lower p k (-a) :=
  fun i => by rw [map_neg, ha, neg_zero]

theorem Lower.tangent (ha : Lower p k a) (i : σ) (j : Fin s) :
    Lower p k (D p i j a) :=
  fun i' => by rw [commute_D, ha, map_zero]

theorem word_nil : word p k [] f = f := by rw [word]; rfl

theorem word_cons (i : σ) (w : List σ) :
    word p k (i :: w) f = D p i k (word p k w f) := by rw [word]; rfl

theorem Lower.word_mul (ha : Lower p k a) (w : List σ) :
    word p k w (a * f) = a * word p k w f := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i w ih =>
    rw [word_cons, word_cons, ih, Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

theorem word_tangent (i : σ) (j : Fin s) (w : List σ) :
    word p k w (D p i j f) = D p i j (word p k w f) := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i' w ih => rw [word_cons, word_cons, ih, commute_D]

theorem Supported.terminal {T : Finset (List σ)} (hs : Supported p k T f)
    (P : WP σ s K → Prop) (h0 : ¬P 0) (hf : P f) :
    ∃ w ∈ T, P (word p k w f) ∧ ∀ i, ¬ P (D p i k (word p k w f)) := by
  classical
  have mem (w : List σ) (hw : P (word p k w f)) : w ∈ T := by
    by_contra hn
    rw [hs w hn] at hw
    exact h0 hw
  let S := T.filter (fun w => P (word p k w f))
  have hS (w : List σ) : w ∈ S ↔ P (word p k w f) :=
    Finset.mem_filter.trans (and_iff_right_of_imp (mem w))
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image List.length
    ⟨[], (hS []).mpr (by rwa [word_nil])⟩
  rw [hS] at hw
  refine ⟨w, mem w hw, hw, fun i => ?_⟩
  rw [← word_cons]
  intro hn
  have := hmax (i :: w) ((hS _).mpr hn)
  simp at this

theorem Supported.top {T : Finset (List σ)} (hs : Supported p k T f) (h : f ≠ 0) :
    ∃ w ∈ T, word p k w f ≠ 0 ∧ Lower p k (word p k w f) := by
  simpa only [not_not, ne_eq, Lower] using hs.terminal (· ≠ 0) (not_not_intro rfl) h

variable {d : ℝ}

theorem deg_tangent' (hd : Deg (wt p) d f) (i : σ) (k : Fin s) :
    Deg (wt p) d (D p i k f) :=
  (D_degree p hd i k).mono (sub_le_self _ (by positivity))

theorem deg_word (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) (d - w.length * (p : ℝ) ^ k.val) (word p k w f) := by
  induction w with
  | nil => simpa [word_nil]
  | cons i w ih =>
    rw [word_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i k

theorem deg_word' (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) d (word p k w f) :=
  (deg_word hd w).mono (sub_le_self _ (by positivity))

theorem mem_words [Finite σ] {L : ℕ} {w : List σ} :
    w ∈ words σ L ↔ w.length ≤ L := by
  simp [words]

theorem supported [Finite σ] {L : ℕ} (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) :
    Supported p k (words σ L) f := by
  intro w hw
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (deg_word hd w)
  rw [sub_neg]
  gcongr
  simpa [mem_words] using hw

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Saturation
attribute [-instance] _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial _root_.OAI.RingTheory.LogValuation.trivialValuation_nonpos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Saturation and a determinant step

Here and in the upper-level argument let:

* `j`, `k` be two levels; eventually `k = j + 1`;
* `δ` be a fixed tangent derivative at level `j`;
* `v = μ s` be the ordinary log norm;
* `v⁺ = μ j` be the enlarged log norm at level `j`, so `δ` is
  non-expansive in `v⁺`;
* "lower" mean killed by all tangent derivatives at level `k`.

Make explicit a saturation under `δ` and certain linear operations;
we'll prove that it preserves a `v` bound up to a small error. This is
important because using the crude `v` estimate on each differentiation
separately would cost too much in total.

Key algebraic step: if `L` is a word at `k` and `Lf` nonzero lower, and
`h` is in the saturation of `f`, then

`(Lf) h - (Lh) f`

is in the saturation of

`(Lf) (δf) - δ(Lf) f`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v⁺" => g.μ j.val
local notation "δ" => D p i j

namespace Sat

theorem zero : Sat g j k i f 0 :=
  combine self self Lower.one Lower.zero Lower.zero one_ne_zero
    (by simp) (by simp) (by simp)

theorem add {x y} (hx : Sat g j k i f x) (hy : Sat g j k i f y) :
    Sat g j k i f (x + y) :=
  combine hx hy Lower.one Lower.one Lower.one one_ne_zero le_rfl le_rfl (by simp)

theorem iterate (n : ℕ) : Sat g j k i f (δ^[n] f) := by
  induction n with
  | zero => exact self
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.tangent

theorem plus (hh : Sat g j k i f h) : v⁺ h ≤ v⁺ f := by
  induction hh with
  | self => exact le_rfl
  | tangent _ ih => exact (g.free i j _).trans ih
  | combine _ _ _ _ _ hu hb hc he ih₁ ih₂ =>
    apply WithBot.le_of_add_le_add_left (v⁺.ne_bot hu)
    rw [← v⁺.map_mul, he]
    exact v⁺.map_add_le (by rw [v⁺.map_mul]; exact add_le_add hb ih₁)
      (by rw [v⁺.map_mul]; exact add_le_add hc ih₂)

theorem eq_zero (hh : Sat g j k i f h) (hf : f = 0) : h = 0 :=
  v⁺.eq_bot_iff.mp (bot_unique (hh.plus.trans_eq (by rw [hf, v⁺.map_zero])))

theorem on_word (hh : Sat g j k i f h) (w : List σ) :
    Sat g j k i (word p k w f) (word p k w h) := by
  induction hh with
  | self => exact self
  | tangent _ ih => rw [word_tangent]; exact ih.tangent
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    rw [← hlu.word_mul, he, map_add, hlb.word_mul, hlc.word_mul]

theorem lower (hh : Sat g j k i f h) (hf : Lower p k f) : Lower p k h := by
  intro i'
  have hx := hh.on_word [i']
  simp only [word_cons, word_nil] at hx
  exact hx.eq_zero (hf i')

variable {w : List σ}
local notation "L" => word p k w

/-- Cross elimination at a leading tangent derivative.

Write `a = Lf`, `G = a δf - (δa) f`, `T(h) = a h - (Lh) f`.
In the tangent step,

`T(δh) = δT(h) + ((Lh) G - (δa) T(h))/a`.

That correction is allowed since `Lh` is lower with `v⁺(Lh) ≤ v⁺(a)`,
and similarly for `δa`. -/
theorem eliminate (hh : Sat g j k i f h) (ha : Lower p k (L f)) (hne : L f ≠ 0) :
    Sat g j k i (L f * δ f - δ (L f) * f) (L f * h - L h * f) := by
  induction hh with
  | self => rw [sub_self]; exact zero
  | @tangent h hh ih =>
    rw [word_tangent, ← add_sub_cancel (δ (L f * h - L h * f)) (L f * δ h - δ (L h) * f)]
    have hb := hh.on_word w
    refine ih.tangent.add (combine self ih ha (hb.lower ha) (ha.tangent i j).neg hne
      hb.plus (by rw [v⁺.map_neg]; exact g.free i j _) ?_)
    rw [map_sub, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    have hL := congrArg L he
    rw [hlu.word_mul, map_add, hlb.word_mul, hlc.word_mul] at hL
    linear_combination L f * he - f * hL

end Sat
end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_ValuationInduction
attribute [-instance] _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss _root_.OAI.RingTheory.LogValuation.instFaithfulTrivialValuation
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial _root_.OAI.RingTheory.LogValuation.trivialValuation_nonpos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The upper-level induction step

Assuming the log norm estimates for lower polynomials at suitable scale,
show saturation has small cost even in the ordinary log norm, by induction
on the number of words. Since iterating `δ` advances to level `k`, this
controls every level-`k` tangent derivative.

A final application to terminal words achieves both log norm estimates at level `k`.
-/

section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {a f h : WP σ s K}

attribute [local instance] Data.faithful
local notation "v" => g.μ s
local notation "v⁺" => g.μ j.val
local notation "δ" => D p i j

variable {c : WithBot Γ} {d : ℝ}

theorem Stable.mono (st : Stable g j k d c) {d' : ℝ} (hle : d' ≤ d) :
    Stable g j k d' c :=
  ⟨st.cheap, fun ha hd => st.lower ha (hd.mono hle)⟩

theorem Stable.nonneg (st : Stable g j k d c) : 0 ≤ c :=
  le_trans (nsmul_nonneg g.nonneg _) st.cheap

variable {T : Finset (List σ)} {w : List σ}

open scoped Classical in
variable (i j) in
theorem Supported.erase (hs : Supported p k T f) (ha : Lower p k a)
    (hw : word p k w f = a) :
    Supported p k (T.erase w) (a * δ f - δ a * f) := by
  intro l hl
  rw [map_sub, ha.word_mul, word_tangent, (ha.tangent i j).word_mul]
  by_cases he : l = w
  · rw [he, hw, mul_comm, sub_self]
  · rw [hs l (fun hl' => hl (Finset.mem_erase.mpr ⟨he, hl'⟩))]
    simp

/-- Paying at most `c` per word, the ordinary norm is preserved by saturation. -/
theorem Sat.bound (hh : Sat g j k i f h) (hs : Supported p k T f)
    (hd0 : 0 ≤ d) (hf : Deg (wt p) d f) (st : Stable g j k (2 ^ T.card * d) c) :
    v h ≤ v f + T.card • c := by
  classical
  induction T using Finset.strongInductionOn generalizing d f h with
  | _ T ih =>
    by_cases hz : f = 0
    · rw [hh.eq_zero hz, (v).map_zero]
      exact bot_le
    obtain ⟨w, hw, hne, ha⟩ := hs.top hz
    let a := word p k w f
    let b := word p k w h
    let z := a * δ f - δ a * f
    have hda : Deg (wt p) d a := deg_word' hf w
    have hdz : Deg (wt p) (d + d) z :=
      (hda.mul (deg_tangent' hf i j)).sub ((deg_tangent' hda i j).mul hf)
    have he : v (a * h - b * f) ≤ v z + (T.erase w).card • c := by
      apply ih _ (Finset.erase_ssubset hw) (hh.eliminate ha hne) (hs.erase j i ha rfl)
        (add_nonneg hd0 hd0) hdz
      rwa [← two_mul, ← mul_assoc, ← pow_succ, Finset.card_erase_add_one hw]
    have hpow : d ≤ 2 ^ T.card * d := le_mul_of_one_le_left hd0 (one_le_pow₀ (by norm_num))
    have hba : v b ≤ v a + c := calc
      _ ≤ v⁺ b := g.enlarge j b
      _ ≤ v⁺ a := (hh.on_word w).plus
      _ ≤ _ := (le_max_right ..).trans ((st.mono hpow).lower ha hda hne)
    have cheap (x) : v (δ x) ≤ v x + c :=
      (g.tangent i j x).trans (add_le_add le_rfl st.cheap)
    have hvz : v z ≤ v a + (v f + c) := by
      apply (v).map_sub_le
      · rw [(v).map_mul]
        exact add_le_add le_rfl (cheap f)
      · rw [(v).map_mul, add_comm (v f), ← add_assoc]
        exact add_le_add (cheap a) le_rfl
    change a ≠ 0 at hne
    apply WithBot.le_of_add_le_add_left ((v).ne_bot hne)
    rw [← (v).map_mul, ← Finset.card_erase_add_one hw, succ_nsmul',
      ← sub_add_cancel (a * h) (b * f)]
    apply (v).map_add_le
    · rw [← add_assoc (v f), ← add_assoc]
      exact he.trans (add_le_add hvz le_rfl)
    · rw [(v).map_mul, add_comm (v f), ← add_assoc]
      exact add_le_add (hba.trans (add_le_add le_rfl
        (le_add_of_nonneg_right (nsmul_nonneg st.nonneg _)))) le_rfl

variable {L : ℕ} [Finite σ] [CharP K p]
local notation "N" => Finset.card (words σ L)
local notation "S" => (p : ℝ) ^ k.val

/-- Each application of a level-`k` tangent now costs at most `N • c`.
Here is where iterating `p` times to advance one slot is crucial. -/
theorem Stable.word_bound (hj : k.val = j.val + 1) (hd : Deg (wt p) (L * S) f)
    (st : Stable g j k (2 ^ N * (L * S)) c) (l : List σ) :
    v (word p k l f) ≤ v f + (l.length * N) • c := by
  induction l with
  | nil => simp [word_nil]
  | cons i l ih =>
    have hx := deg_word' (k := k) hd l
    rw [word_cons, ← iterate_D p i j k hj, List.length_cons, add_mul,
      one_mul, add_smul, ← add_assoc]
    exact ((Sat.iterate p).bound (supported hx) (by positivity) hx st).trans
      (add_le_add ih le_rfl)

/-- Upper-level step.

* Lower bound: choose a last nonzero tangent derivative. By the lower
  polynomial estimate, its log norm isn't much below zero.
* Comparison: choose a last tangent derivative that preserves the
  enlarged log norm (at level `k`, not `j`). By `Data.recover`, that
  derivative no longer benefits from the enlargement.

In both cases apply the cost bound in the ordinary log norm for the
chosen derivative. -/
theorem Stable.advance (hj : k.val = j.val + 1) (hL : L < p)
    (st : Stable g j k (2 ^ N * (L * S)) c)
    (hf : f ≠ 0) (hd : Deg (wt p) (L * S) f) :
    max 0 (g.μ k.val f) ≤ v f + (L * N + 1) • c := by
  rw [succ_nsmul, ← add_assoc]
  have cost {l : List σ} (hl : l ∈ words σ L) :
      v (word p k l f) ≤ v f + (L * N) • c :=
    (st.word_bound hj hd l).trans (add_le_add le_rfl
      (nsmul_le_nsmul_left st.nonneg (Nat.mul_le_mul_right _ (mem_words.mp hl))))
  refine max_le ?_ ?_
  · obtain ⟨l, hl, hne, hlo⟩ := (supported hd).top hf
    have st' := st.mono (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    exact le_trans ((le_max_left ..).trans (st'.lower hlo (deg_word' hd l) hne))
      (add_le_add (cost hl) le_rfl)
  · obtain ⟨l, hl, hpres, hlast⟩ := (supported hd).terminal
      (fun x => g.μ k.val f ≤ g.μ k.val x) (by simpa using hf) le_rfl
    apply hpres.trans
    refine le_trans ?_ ((cost hl).trans (le_add_of_nonneg_right st.nonneg))
    by_contra! h
    obtain ⟨i, hi⟩ := g.recover k hL (deg_word' hd l) h
    exact hlast i (hpres.trans hi)

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_ValuedZeroEstimate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
attribute [-simp] _root_.OAI.NumberTheory.ABC.Count.powX_one _root_.OAI.NumberTheory.ABC.Count.pull_one _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.RingTheory.LogValuation.comap_mvGauss_C _root_.OAI.RingTheory.LogValuation.monoidGauss_single _root_.OAI.RingTheory.LogValuation.mvGauss_C _root_.OAI.RingTheory.LogValuation.mvGauss_X _root_.OAI.RingTheory.LogValuation.mvGauss_monomial _root_.OAI.RingTheory.LogValuation.trivialValuation_nonpos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Fintype σ] [Field K]
variable {s p : ℕ} [NeZero s] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s}

attribute [local instance] Data.faithful
local notation "v" => g.μ s
local notation "v⁺" => g.μ j.val

variable {f : WP σ s K}
local notation "r" => Fintype.card σ
local notation "A" => 1 + r * (2 + M)

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem scale_bot {n : ℕ} (hn : n ≠ 0) : n • (⊥ : WithBot Γ) = ⊥ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [succ_nsmul, WithBot.add_bot]

theorem cancel {a b : WithBot Γ} {n : ℕ} (hn : n ≠ 0) :
    n • a ≤ n • b → a ≤ b := by
  cases a with
  | bot => exact fun _ => bot_le
  | coe a =>
    rw [← WithBot.coe_nsmul]
    cases b with
    | bot =>
      rw [scale_bot hn]
      intro h
      exact (WithBot.coe_ne_bot (bot_unique h)).elim
    | coe b => rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, WithBot.coe_le_coe,
        nsmul_le_nsmul_iff_right hn]; exact id

theorem scale_max (x : WithBot Γ) (n : ℕ) :
    n • max 0 x = max 0 (n • x) := by
  have mono : Monotone (fun y : WithBot Γ => n • y) := fun _ _ h => nsmul_le_nsmul_right h _
  simpa using mono.map_max (a := 0) (b := x)

local notation "P" => p ^ k.val

/-- One application of Frobenius extraction preserves both estimates,
with tolerance loss `A`. -/
theorem extract (root : Root.Compare) {L : ℕ} (hj : k.val = j.val + 1)
    (ih : Bound g j L) (h : Lower p k f)
    (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) (hn : f ≠ 0) :
    max 0 (v⁺ f) ≤ v f + (A * P) • g.t := by
  have tangent (i l x) : v (D p i l x) ≤ v x + p ^ l.val • (M • g.t) := by
    rw [← mul_smul, mul_comm]
    exact g.tangent i l x
  rw [hj, pow_succ', mul_left_comm] at hd
  obtain ⟨x, hx, hplus, hord⟩ := root k v⁺ v g.nonneg (nsmul_nonneg g.nonneg M)
    (g.slot _) (g.slot _) tangent h hd
  have hne : x ≠ 0 := by
    intro hz
    rw [hz, v⁺.map_zero, scale_bot (Fact.out (p := p.Prime)).ne_zero, WithBot.bot_add] at hplus
    exact v⁺.ne_bot hn (bot_unique hplus)
  have step : p • max 0 (v⁺ x) ≤ p • v x + P • g.t := by
    rw [hj, pow_succ', mul_smul, ← smul_add]
    exact nsmul_le_nsmul_right (ih hne hx) _
  calc
    _ ≤ p • max 0 (v⁺ x) + (r * P) • g.t :=
      max_le (add_nonneg (nsmul_nonneg (le_max_left ..) _) (nsmul_nonneg g.nonneg _))
        (hplus.trans (add_le_add (nsmul_le_nsmul_right (le_max_right ..) p) le_rfl))
    _ ≤ v f + (r * P) • (g.t + M • g.t) + P • g.t + (r * P) • g.t :=
      add_le_add (step.trans (add_le_add hord le_rfl)) le_rfl
    _ = _ := by
      rw [smul_add, ← mul_smul, ← add_smul]
      simp only [add_assoc, ← add_smul]
      ring_nf

/-- Amplify before extraction. This reduces the tolerance needed at
scale `P`, without asking for a smaller tolerance at the previous level. -/
theorem amplify (root : Root.Compare) {L H C : ℕ} (hj : k.val = j.val + 1)
    (hpos : H ≠ 0) (hcost : M * p ^ j.val ≤ C) (hampl : A * P ≤ H * C)
    (ih : Bound g j (H * L)) :
    Stable g j k (L * (p : ℝ) ^ k.val) (C • g.t) := by
  refine ⟨nsmul_le_nsmul_left g.nonneg hcost, ?_⟩
  intro x h hd hn
  have hl : Lower p k (x ^ H) := fun i => by
    rw [Derivation.leibniz_pow, h]
    simp
  apply cancel hpos
  rw [scale_max, smul_add, ← v⁺.map_pow, ← (v).map_pow, ← mul_smul]
  exact (extract root hj ih hl (by rw [Nat.cast_mul, mul_assoc]; exact hd.pow H)
    (pow_ne_zero H hn)).trans (add_le_add le_rfl (nsmul_le_nsmul_left g.nonneg hampl))

variable {L : ℕ}
local notation "N" => Finset.card (words σ L)
local notation "B" => L * N + 1

/-- A level jump. `B` is the number of error units allowed in the
upper-level argument. Use `P / B` as one error unit there, and
amplify by `A * 2 * B` here (a factor independent of `p`). -/
theorem Bound.step (root : Root.Compare) (hj : k.val = j.val + 1)
    (hL : L < p) (hp : (M + 1) * B ≤ p)
    (ih : Bound g j ((A * 2 * B) * (2 ^ N * L))) :
    Bound g k L := by
  have hB : 0 < B := by omega
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).pos
  have hc : (M + 1) * p ^ j.val ≤ P / B := by
    rw [Nat.le_div_iff_mul_le hB, mul_right_comm, hj, pow_succ']
    exact Nat.mul_le_mul_right _ hp
  have hbig : 1 ≤ P / B := le_trans (Nat.mul_pos (Nat.zero_lt_succ M) (pow_pos hp1 _)) hc
  have hround : P ≤ 2 * (B * (P / B)) := by
    have hb := Nat.mul_le_mul_left B hbig
    have := Nat.mod_add_div P B
    have := Nat.mod_lt P hB
    omega
  have hcost : M * p ^ j.val ≤ P / B :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_succ M)) hc
  have hampl : A * P ≤ A * 2 * B * (P / B) := by
    rw [mul_assoc (A * 2), mul_assoc]
    exact Nat.mul_le_mul_left _ hround
  have st := amplify root hj (by positivity) hcost hampl ih
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] at st
  intro x hn hd
  apply (st.advance hj hL hn hd).trans
  rw [← mul_smul]
  exact add_le_add le_rfl (nsmul_le_nsmul_left g.nonneg (Nat.mul_div_le _ _))

open Filter

/-- The valued estimate, given Frobenius extraction with comparison. -/
theorem estimate (root : Root.Compare) : Estimate := by
  intro τ _ s _ m l k
  induction k using WellFoundedLT.induction generalizing l with
  | ind k ih =>
    by_cases hz : k.val = 0
    · filter_upwards [eventually_gt_atTop l] with p hp
      intro _ K _ _ _ Γ _ _ _ g f hn hd
      rw [hz, pow_zero, mul_one] at hd
      obtain ⟨ha, hb⟩ := g.base hp hn hd
      rw [hz]
      exact (max_le le_rfl hb).trans (add_nonneg ha (nsmul_nonneg g.nonneg _))
    · let j : Fin s := ⟨k.val - 1, by omega⟩
      have hj : k.val = j.val + 1 := by dsimp [j]; omega
      let a := 1 + Fintype.card τ * (2 + m)
      let n := (words τ l).card
      let b := l * n + 1
      filter_upwards [eventually_gt_atTop l, eventually_ge_atTop ((m + 1) * b),
        ih j (by omega) (a * 2 * b * (2 ^ n * l))] with p hl hp h
      intro _ K _ _ _ Γ _ _ _ g f hn hd
      exact Bound.step root hj hl hp (fun {_} => h g) hn hd

end OAI.NumberTheory.ABC.Effective.Line.Valued
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_Nonvanishing
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonvanishing on the line

Frobenius comparison gives a valued zero estimate and hence a large
invariant derivative. The span identity and degree restoration then
yield a nonvanishing polynomial at each admissible ratio.
-/

namespace OAI.NumberTheory.ABC.Effective.Line

theorem nonvanishing : Nonvanishing := by
  refine Specialize.reduction ABC.Count.auxBound ?_ restore
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end OAI.NumberTheory.ABC.Effective.Line
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_ThermalPrice_Operator
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Euclidean and operator norm basics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero

@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)

@[fun_prop] lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_RepeatedTarget
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC Cost NumberField
open Real (log)

/-- Contradiction from a bounded range of prices and an improvement of more
than `1/(2*mstar)` per step. -/
private lemma exhaust (σ : Scale) {ι : Type} [Finite ι] [Nonempty ι]
    (benchmark : ℝ) (cost : ℕ → ι → ℝ)
    (bounds : ∀ n a, 0 < n →
      benchmark - 3 * σ.n * σ.S ^ 120 ≤ cost n a ∧ cost n a ≤ benchmark)
    (step : ∀ i : Fin σ.N, 1 ≤ i.val → ∀ a,
      ∃ b, cost i.val a + 1 / (2 * σ.mstar) < cost (i.val + 1) b) : False := by
  choose a ha using fun n => Finite.exists_max (cost n)
  obtain ⟨i, hi, slow⟩ := Cost.small_step (σ := σ) (fun n => cost n (a n)) (by
    linear_combination (bounds σ.N (a σ.N) σ.N_pos_q842).2 + (bounds 1 (a 1) (by decide)).1)
  obtain ⟨b, hb⟩ := step i hi (a i.val)
  exact hb.not_ge ((ha _ b).trans slow)

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (d : Data K p.σ p.Label)

/-- If the first n positions agree after a ring map (e.g., before appending,
or modulo an auxiliary prime), so do the stacks up to length n. -/
private lemma consistent {A : Type} [CommRing A] (φ : 𝓞 K →+* A)
    (n : ℕ) (f g : Fin p.σ.N → p.Label)
    (h : ∀ i : Fin p.σ.N, i.val < n →
      (∀ l r c, φ (d.probe (f i) l r c) = φ (d.probe (g i) l r c)) ∧
      (∀ j y x, φ (d.R (f i) j y x) = φ (d.R (g i) j y x))) :
    φ ∘ (d.restrict f).U n = φ ∘ (d.restrict g).U n := by
  funext ⟨⟨a, x, ⟨i, l, y, c⟩, b⟩, r⟩
  refine ((d.restrict f).map_stack_apply φ _ a x i l y c b r).trans ?_
  refine Eq.trans ?_ ((d.restrict g).map_stack_apply φ _ a x i l y c b r).symm
  refine congrArg (fun z => if a = (d.restrict f).minus ∘ x ∧
      b = (d.restrict f).plus ∘ y then z else 0) ?_
  by_cases hi : i.val < n
  · simp only [Data.old, ite_eq_left hi]
    obtain ⟨hp, hR⟩ := h i hi
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun j _ => ?_)) ?_
    · exact ((map_intCast φ _).symm.trans (hR j _ _)).trans (map_intCast φ _)
    · change φ (d.probe (f i) d.first r c - d.probe (f i) l r c) =
        φ (d.probe (g i) d.first r c - d.probe (g i) l r c)
      rw [map_sub, map_sub, hp d.first r c, hp l r c]
  · simp only [Data.old, ite_eq_right hi]
    change _ * φ 0 = _ * φ 0
    rw [map_zero, mul_zero, mul_zero]

/-- The replacement-stack congruence at ℓ. -/
private lemma congruent (hc : Controlled p d.toLooseProbeData)
    (ℓ : p.primes)
    (hr : ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j))
    (n : ℕ) (f g : Fin p.σ.N → p.Label)
    (h : ∀ i, f i = g i ∨ f i = none ∧ g i = some ℓ)
    (x : (d.restrict f).X) :
    (ℓ.val : 𝓞 K) ∣ (d.restrict f).U n x - (d.restrict g).U n x := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  refine congrFun (consistent d (Ideal.Quotient.mk _) n f g ?_) x
  intro i _
  rcases h i with same | ⟨target, repl⟩
  · rw [same]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [target, repl]
  constructor
  · intro a r c
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hc.congr ℓ a r c
  · intro j y z
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hR : (d.R (some ℓ) j y z : ZMod ℓ) = d.R none j y z := congrFun (congrFun (hr j) y) z
    simpa using map_dvd (Int.castRingHom (𝓞 K)) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hR)

/-- Tall enough for the price jump on any list. -/
private lemma tall (hc : Controlled p d.toLooseProbeData)
    (hd : log (Fintype.card d.D) ≤ p.H ^ 3) (f : Fin p.σ.N → p.Label) :
    (d.restrict f).Tall (Cost.threshold p.σ) := by
  intro i
  change _ ≤ d.h (f i)
  rw [hc.height]
  exact tall_height_q842 p _ _ _ hc.row hc.col hd (f i)

/-- A saving at the target, with height dominating previous positions. -/
private lemma wins (hc : Controlled p d.toLooseProbeData)
    (i : Fin p.σ.N) (f : Fin p.σ.N → p.Label)
    (target : f i = none) (old : ∀ j, j < i → f j ≠ none) :
    (d.restrict f).Wins i := by
  constructor
  · intro j hj
    change p.σ.separation * d.h (f j) ≤ d.h (f i)
    rw [target, hc.height]
    cases h : f j with
    | none => exact (old j hj h).elim
    | some ℓ => exact height_gap_q842 p ℓ
  · change d.Saves (f i)
    rw [target]
    exact hc.saving

private lemma retained {x y z m : ℝ} (jump : x + 1 / m < y)
    (transfer : y ≤ z + 1 / (2 * m)) :
    x + 1 / (2 * m) < z := by
  rw [div_mul_eq_div_div_swap] at transfer ⊢
  linarith

/-- No decoding with a saving target and a supply of replacements. -/
theorem obstruction : Obstruction := by
  intro p K _ _ d hc hd hr dec
  obtain ⟨H, menu, recov⟩ := Cost.prices_q842 K
  -- `restrict` along any list uses this same layout and benchmark.
  let blank := d.restrict (fun _ : Fin p.σ.N => none)
  let cost (n : ℕ) (f : Fin p.σ.N → p.Label) :=
    H.real blank.layout (algebraMap (𝓞 K) K ∘ (d.restrict f).U n)

  have bounds (n : ℕ) (f : Fin p.σ.N → p.Label) (hn : 0 < n) :=
    (Cost.boundSpec_q842 (d.restrict f) H (dec f)).1 n hn
  let cheap (e : Fin p.σ.N → p.primes) (j : Fin p.σ.N) : p.Label := some (e j)
  have : Nonempty (↥p.primes) :=
    (Finset.card_pos.mp
      (Nat.cast_pos.mp ((pow_pos p.H_pos_q842 _).trans_le p.primes_card_q842))).to_subtype
  refine exhaust p.σ blank.P (fun n e => cost n (cheap e)) ?_ ?_
  · intro n e hn
    exact ⟨(bounds n (cheap e) hn).lower, (bounds n (cheap e) hn).upper⟩
  intro i hi e

  -- Adjoin the target after the first i positions, obtaining the larger jump.
  let f (j : Fin p.σ.N) := if j = i then none else cheap e j
  let n := i.val + 1
  have target : f i = none := ite_eq_left rfl
  have win := wins d hc i f target (by intro j hj; simp [f, hj.ne, cheap])
  have ht := tall d hc hd f
  have jump : cost i.val (cheap e) + 1 / p.σ.mstar < cost n f := by
    have same : cost i.val (cheap e) = cost i.val f :=
      congrArg (H.real blank.layout) (consistent d (algebraMap (𝓞 K) K) i.val _ f (by
        intro j hj
        rw [show f j = cheap e j from ite_eq_right (ne_of_lt (show j < i from hj))]
        exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩))
    rw [same]
    exact Cost.price_jump_q842 (d.restrict f) H menu recov i hi win ht (dec f)

  -- Replace the target at this position (options indexed by primes).
  let rep (ℓ : p.primes) (j : Fin p.σ.N) := if j = i then ℓ else e j
  have rule (ℓ : p.primes) (j : Fin p.σ.N) :
      f j = cheap (rep ℓ) j ∨ f j = none ∧ cheap (rep ℓ) j = some ℓ := by
    by_cases h : j = i <;> simp [h, f, cheap, rep]

  have size := (d.restrict f).height_bound_q842 ht i win
  have bill : (d.restrict f).h i = p.height none := by
    change d.h (f i) = _
    rw [target, hc.height]
  rw [bill] at size

  -- Some option retains half the required jump.
  have hm : 0 < (p.σ.mstar : ℝ) := Nat.cast_pos.mpr p.σ.mstar_pos_q842
  obtain ⟨ℓ, keep⟩ := transfer_q842 H menu _ blank.layout p.primes
    ((d.restrict f).U n) (fun ℓ => (d.restrict (cheap (rep ℓ))).U n)
    (p.height none) (1 / (2 * p.σ.mstar))
    (fun ℓ h => p.prime_q842 ⟨ℓ, h⟩) (by positivity) (transfer_cost_le_card_primes_q842 p)
    p.σ.scene.sites_nonempty_q842 blank.layout_supp_q842
    (bounds n f (Nat.succ_pos _)).ne size.1 size.2
    (fun ℓ => congruent d hc ℓ (hr ℓ) n f _ (rule ℓ))
  exact ⟨rep ℓ, retained jump keep⟩

end OAI.NumberTheory.ABC.Effective.Price
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_OneTarget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective

/-- Simultaneous transport and the price obstruction rule out a single saving target. -/
theorem one_target : Criterion :=
  Assembly.criterion_of_transport_q842 Fold.simultaneous_transport Price.obstruction

end OAI.NumberTheory.ABC.Effective
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective abc

Theorem A of OpenAI, *Effective abc and exceptional hypersurfaces for
higher sums*. Nonvanishing on the line and the one-target obstruction
give a strict radical bound at each sufficiently large height. This
provides a stopping point for the search for the best multiplier.
-/

namespace OAI.NumberTheory.ABC.Effective

/-- Above the height threshold, the logarithm of the radical exceeds
`(1 - η) * log c`. -/
theorem log_radical_bound_oai :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c)) :=
  Rational.log_radical_bound_of_nonvanishing_q842 Line.nonvanishing one_target

end OAI.NumberTheory.ABC.Effective
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.log_radical_bound_oai := @OAI.NumberTheory.ABC.Effective.log_radical_bound_oai
