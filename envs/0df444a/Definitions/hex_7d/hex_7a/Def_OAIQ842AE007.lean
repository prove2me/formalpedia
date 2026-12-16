-- Prove2me | Definitions.hex_7d.hex_7a.Def_OAIQ842AE007
-- name    : OAIQ842AE007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:18:33.239513+00:00
-- url     : https://prove2.me/theorems/7d7aed87-ef7b-51ed-b241-583777aefd74
-- title:
--   Definitions bundle OAIQ842AE007 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 142 declarations of OpenAI's Lean: 139 definitions, 2 inductive types or structures and 1 theorem. The definitions and types are `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_186`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_188`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_189`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_193`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_203`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_207`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_209`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4078`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4091`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4099`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4123`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4192`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4198`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4212`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4217`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4288`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4293`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4305`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4310`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_470`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_479`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_480`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_609`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_621`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_622`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_738`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_741`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_905`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_100`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_102`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_103`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_106`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_108`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_109`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_112`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_115`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_145`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_147`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_150`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_156` and 101 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Effective_Price_Budget`, `ABC_Effective_Rational_Replacement`, `ABC_Polar_LinearPotential`, `ABC_Rational_ResidualBounds`, `ABC_Residual_Extract`, `ABC_Transport_BoxBoundary`, `ABC_Transport_HermiteLeakage`, `ABC_Zero_Tangent`, `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_HeightProfile`, `ExtendedRiemannHypothesis_Price_Height_Obstruction`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Kernel`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_DiskRouting`.
--
--   **Imports.** It imports the bundles `OAIQ842AE000`, `OAIQ842AE001` and `OAIQ842AE002` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE010`; the proofs of `OAI_NumberTheory_ABC_Effective_Fold_Pad_move`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842`, `OAI_NumberTheory_ABC_Effective_Fold_hermite_idTrip`, `OAI.NumberTheory.ABC.Effective.Fold.hermite_idTrip_q842`, `OAI_NumberTheory_ABC_Effective_Rational_log_radical_bound_of_nonvanishing`, `OAI.NumberTheory.ABC.Effective.Rational.log_radical_bound_of_nonvanishing_q842`, `OAI_NumberTheory_ABC_Polar_polar`, `OAI.NumberTheory.ABC.Polar.polar_q842`, `OAI_NumberTheory_ABC_Transport_Box_match_right`, `OAI.NumberTheory.ABC.Transport.Box.match_right_q842`, `OAI_NumberTheory_ABC_Transport_boxTheorems`, `OAI.NumberTheory.ABC.Transport.boxTheorems_q842`, `OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Height_heightObstruction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Fast_slab`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.slab_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_SparseGenus_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_q842`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_PriceGeometry_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Definitions.hex_f1.hex_24.Def_OAIQ842AE001
import Definitions.hex_ec.hex_19.Def_OAIQ842AE002

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

@[reducible] noncomputable def ec59007_541_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_541_1_52

@[reducible] noncomputable def ec59007_541_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_541_1_52

@[reducible] noncomputable def ec59007_799_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 28983296) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 452864) ec59007_799_1_89

@[reducible] noncomputable def ec59007_799_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_799_1_135

@[reducible] noncomputable def ec59007_951_1_283 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_290 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 329268224) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_304 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 176704751403008) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_312 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_318 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_319 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2696300544) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_320 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 353409502806016) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_327 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_332 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_333 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 449383424) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_337 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 299239424) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_340 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 353410131313664) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_341 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_344 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2827281050509312) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_349 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 146625) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_350 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 322575) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_352 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_353 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 628507648) ec59007_951_1_168

@[reducible] noncomputable def ec59007_951_1_355 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 29325) ec59007_951_1_168

@[reducible] noncomputable def ec59007_1512_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_189 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_1512_1_133

@[reducible] noncomputable def ec59007_1512_1_470 :
    Nat → Real → Real :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_451 r)

@[reducible] noncomputable def ec59007_1512_1_479 :
    Nat → Real :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_451 r)

@[reducible] noncomputable def ec59007_1512_1_480 :
    Nat → Real :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_451 r)

@[reducible] noncomputable def ec59007_1512_1_609 :
    Nat → Nat → Real → Real :=
  fun (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_602 r c)

@[reducible] noncomputable def ec59007_1512_1_621 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_602 r c)

@[reducible] noncomputable def ec59007_1512_1_622 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_602 r c)

@[reducible] noncomputable def ec59007_1512_1_738 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_725 r c d)

@[reducible] noncomputable def ec59007_1512_1_741 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_725 r c d)

@[reducible] noncomputable def ec59007_1512_1_905 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_725 r c d) (ec59007_1512_1_480 r)

@[reducible] noncomputable def ec59007_1512_1_4078 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_622 r c

@[reducible] noncomputable def ec59007_1512_1_4091 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_621 r c

@[reducible] noncomputable def ec59007_1512_1_4099 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_905 r c d

@[reducible] noncomputable def ec59007_1512_1_4123 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_741 r c d

@[reducible] noncomputable def ec59007_1512_1_4192 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_4078 r c

@[reducible] noncomputable def ec59007_1512_1_4198 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_4091 r c

@[reducible] noncomputable def ec59007_1512_1_4212 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4099 r c d

@[reducible] noncomputable def ec59007_1512_1_4217 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4123 r c d

@[reducible] noncomputable def ec59007_1512_1_4288 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_4192 r c

@[reducible] noncomputable def ec59007_1512_1_4293 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_4198 r c

@[reducible] noncomputable def ec59007_1512_1_4305 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4212 r c d

@[reducible] noncomputable def ec59007_1512_1_4310 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4217 r c d

open OAI.NumberTheory.Transcendence.Tensor

@[reducible] noncomputable def ec59007_1931_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 75) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 300) (nat_lit 1)

@[reducible] noncomputable def ec59007_1931_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1931_1_52

@[reducible] noncomputable def ec59007_1931_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_52

@[reducible] noncomputable def ec59007_1931_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_42

@[reducible] noncomputable def ec59007_1931_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec59007_1931_1_50

@[reducible] noncomputable def ec59007_1931_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1931_1_48

@[reducible] noncomputable def ec59007_1931_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_48

@[reducible] noncomputable def ec59007_1931_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1931_1_48

@[reducible] noncomputable def ec59007_1931_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_49

@[reducible] noncomputable def ec59007_1931_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec59007_1931_1_52

@[reducible] noncomputable def ec59007_1931_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1931_1_48

@[reducible] noncomputable def ec59007_1931_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_156

@[reducible] noncomputable def ec59007_1931_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_108 ec59007_1931_1_50

@[reducible] noncomputable def ec59007_1931_1_239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_106 ec59007_1931_1_52

@[reducible] noncomputable def ec59007_1931_1_391 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1931_1_373

@[reducible] noncomputable def ec59007_1931_1_406 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec59007_1931_1_391

@[reducible] noncomputable def ec59007_1931_1_407 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1931_1_391

@[reducible] noncomputable def ec59007_1931_1_409 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1931_1_391

@[reducible] noncomputable def ec59007_1931_1_413 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_391

@[reducible] noncomputable def ec59007_1931_1_416 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1931_1_391

@[reducible] noncomputable def ec59007_1931_1_490 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_159 ec59007_1931_1_406

@[reducible] noncomputable def ec59007_1931_1_526 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1931_1_514

@[reducible] noncomputable def ec59007_1931_1_538 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_526

end OAI.NumberTheory.ABC.Effective.Price
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Rational_Replacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational Probes MvPolynomial Real

variable {M : ℕ} {P : Param}

/-! ### Restoring the relation by small multipliers -/

/-! ### Scaling one block of digits -/

def coeffScale (u : Fin 3 → ℤ) : P.Axis → ℤ
  | none => 1
  | some (i, x, _) => if x.val = 0 then u i else 1

/-! ### Building the replacement -/

end OAI.NumberTheory.ABC.Effective.Rational
end
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearPotential
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Koszul exactness in degree one

We'll solve Dⱼ v = yⱼ (where Dⱼ is `down A j`) simultaneously
for all j, working in a finite-dimensional rational vector space.
Here y is a closed 1-form, i.e. satisfies the compatibility
conditions Dⱼ yₗ = Dₗ yⱼ, supported on one low layer of the cube.
By Laplacian positivity, the map from closed 1-forms to closed
1-forms given by divergence followed by gradient is injective.
Thus it's surjective and we can integrate y to v.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A : I → J → ℤ)

/-- Closed 1-forms supported on layer d. -/
def closed [Module ℚ M] (d : ℕ) : Submodule ℚ (J → Finset I → M) where
  carrier := {y | (∀ j, Pure d (y j)) ∧ (∀ j l, down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs, hy j s hs]
    · intro j l
      simp [hx' j l, hy' j l]
  smul_mem' := by
    rintro q y ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul, hy' j l]

variable [Fintype J]

def divergence : (J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l, up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

def lap : (J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ842AE.ABC_Rational_ResidualBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weight bounds in the residual lemma

After removing powers on the formal variables, substitute the digits into
the residual. This preserves the weight and energy bounds as long as
the costs assigned above reflect the degree of the digit polynomials.

The formal expansion allows extra cost on the increment, but here we do
not need it: in the first direction, where the cheap variable is used, the
increment actually vanishes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt Residual Vanishing OAI.NumberTheory.ABC.Count MvPolynomial

variable {σ : Type} {E : ℕ}
variable (F : Form σ E)

/-- The cost assigned to the first coordinate (and increment) for
expansion in direction `ℓ`. -/
def rate (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K

end OAI.NumberTheory.ABC.Rational.Representatives
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Residual_Extract
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Getting the power savings in the formal expansion

Proof of the divisibility of the low-order terms described
in `Formal`. The central lemma `extract` uses §3 stability to
show the divisibility for each factor variable separately. The
simultaneous division is then just monomial division.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Count Vanishing

variable {p s : ℕ} {R ι : Type} [CommRing R]

variable [NeZero s] [DecidableEq (Var ι)]

/-- Weight charging the base slot of factor `i`, plus `pen` times
the increment weight. -/
def penalized (p : ℕ) (pen : ℝ) (i : ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1 + pen • incWt p

end OAI.NumberTheory.ABC.Residual
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask boxes: cardinality and boundary estimates

For the uniform measure on an integral box, an injection that rarely
leaves the box can be realized except on the rare set by a permutation.
If the displacement in each coordinate is small compared to the side
length, the boundary estimate is immediate by taking a union bound over
coordinates.

`match_left`, `match_right`: left and right multiplication by a fixed
element whose dilation is close to the identity. The only estimate on
the displacement we need is the matrix bound in `Dilation`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Box

open Real Decoder BoxAux

variable {s : ℕ} {L d B : ℝ}

/-- Width of boundary layer at a root. -/
def margin (B d : ℝ) (r : Root s) : ℕ :=
  ⌊exp (s - d + r.step * B)⌋₊

def boundary (d : ℝ) (x : Box s B) : Prop :=
  ∃ r, (x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val + margin B d r

end OAI.NumberTheory.ABC.Transport.Box
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteLeakage
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

open Module (finrank)

namespace Line

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)

variable (m : ℕ)

/-- Stack samples slot-by-slot for vector-valued polynomials. -/
def stack (t : ℤ) :
    (V → degreeLT K (m * ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t : K)).comp (LinearMap.proj v))

/-- Slotwise sum of enlarged packets. -/
def plusSpace (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t + i.1.val)

/-- Sampled after translation; required to be in `plusSpace` before translation. -/
def transported (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)

/-- Shift the lifts by monomials, keeping total degree below the sample count. -/
def family (j : Fin (m * ν - D) × B) (v : V) : degreeLT K (m * ν) :=
  ⟨X ^ j.1.val * L.w j.2 v, mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩

/-- Joint space bounding the columns of the discrepancy. -/
def joint (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t

def project : (Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _

def delta (t : ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t + i.1.val)) (matrix (t : K))

end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

section
-- module Solutions.OAIQ842AE.ABC_Zero_Tangent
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

section
variable [DecidableEq σ]

def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0

end

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0

end Price

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/
end
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable {X I : Type}
  [Fintype I]

variable [Finite X]

lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_Height_Obstruction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From archimedean to finite-place obstruction

Suppose we have a purely archimedean obstruction to exponential
savings (`ArchOnly`). We upgrade to `ColdPrice.height`: finite
places, with cheap perturbations, enter the height inequality.

Idea. If height is violated at a high power, we can patch perturbations
for the different finite places by scalar linear combinations.
We now have an integral tensor T, and a cheaper Z, so that T-Z
at finite places and T at infinity fit some rates with negative
mean. We want to:

* Rescale T-Z to be integral, with (rescaled) T archimedean-small;
* Amplify the expansion T-Z at infinity to violate `ArchOnly`.

But: Z can have uncontrolled size at infinity. So *first* we
amplify at finite places, using T = (T-Z) + Z. This trades a small
change in rates for a situation with control (at worst exponential
size at infinity, with price gap growing linearly).

* `Pair.amplify`: the first (finite-place) amplification.
* `Pair.endgame`: the second (archimedean) amplification.
* `Pair.obstruction`: putting these together.
* `archOnly_height`: applying this to prove the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge

variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}

variable [NumberField K]

/-- A tensor under consideration, with a cheap perturbation Z.
Finite-place bounds are estimated *with* the perturbation. -/
structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_Batcher
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

/-! ## Explicit-layer API -/

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Fermion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Energy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Shared_SpectralBooks_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickApproximation

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSLRealize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: exposing bounded local equations

To turn the witness bits into a graph, expose a derivation as a finite
family of (possibly wide) local constraints with unique solution at
each given input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

variable {J : Type}

open WirePlan (Ref read)

namespace WirePlan

def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl

def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)

end WirePlan

/-! ### Grid constraints

For the Slab construction we turn the finite system of constraints into
a horizontal/vertical word system, still with unique trace. Each row carries
one bit (like the horizontal lines of a crossover grid), and each column,
a word. Consistency tests can happen at every intersection.

Compare `OAI/LinearAlgebra/SpectralBooks/GridPin`, e.g. GridPinTables,
for crossings carrying bits and implementing bipartite constraints/relations
for independent sets. We use the same layout with wider alphabets, and split
off this description layer from geometry.
-/

variable {b n : ℕ}

namespace WirePlan

variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))

def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k

def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)

def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)

end WirePlan

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}


namespace Route

variable {s : Finset V} {R : Endo V}

section Merge

variable [DecidableEq V]

def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl


end Merge


end Route

namespace Route

def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]

end Route


end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2


open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end


