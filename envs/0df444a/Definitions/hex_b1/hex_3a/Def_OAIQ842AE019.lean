-- Prove2me | Definitions.hex_b1.hex_3a.Def_OAIQ842AE019
-- name    : OAIQ842AE019
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:21:40.334901+00:00
-- url     : https://prove2.me/theorems/b13ab7e2-2654-554d-96da-67664f0efce8
-- title:
--   Definitions bundle OAIQ842AE019 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1295 declarations of OpenAI's Lean: 1215 definitions, 6 inductive types or structures, 1 instance and 73 theorems. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_118`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_120`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_121`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_122`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_123`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_124`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_125`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_126`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_127`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_128`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_129`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_130`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_131`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_132`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_136`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_140`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_141`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_142`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_144`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_147`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_148`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_149`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_150`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_152`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_153`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_154`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_155`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_156`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_157`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_158`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_159`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_160`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_161`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_163`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_164`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_165`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_166`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_167`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_168`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3808_1_169` and 1181 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Effective_Fold_CongruenceBridge`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Diagonal_SeparatorConstruction`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_AmplifyPrice`, `Transcendence_Tensor_Robust_Final`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Routes`, `Transcendence_Tensor_Robust_Spec`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Tropical_Block`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_Tropical_Trajectory`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_LogPrice`.
--
--   **Imports.** It imports the bundles `OAIQ842AE003`, `OAIQ842AE004` and `OAIQ842AE005` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE008`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_26.hex_e5.Def_OAIQ842AE004
import Definitions.hex_d6.hex_3d.Def_OAIQ842AE005

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec83087_3808_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_3808_1_3

@[reducible] noncomputable def ec83087_3808_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_22

@[reducible] noncomputable def ec83087_3808_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_22

@[reducible] noncomputable def ec83087_3808_1_36 :
    Nat :=
  ec83087_3808_1_32 (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_37 :
    Nat :=
  ec83087_3808_1_30 (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_48 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec83087_3808_1_36

@[reducible] noncomputable def ec83087_3808_1_49 :
    Nat :=
  ec83087_3808_1_30 ec83087_3808_1_3

@[reducible] noncomputable def ec83087_3808_1_53 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3808_1_37

@[reducible] noncomputable def ec83087_3808_1_58 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_3808_1_53

@[reducible] noncomputable def ec83087_3808_1_67 :
    Nat :=
  Nat.add ec83087_3808_1_48 ec83087_3808_1_49

@[reducible] noncomputable def ec83087_3808_1_74 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec83087_3808_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3808_1_74

@[reducible] noncomputable def ec83087_3808_1_83 :
    Real :=
  ec83087_3808_1_4 ec83087_3808_1_74

@[reducible] noncomputable def ec83087_3808_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_115

@[reducible] noncomputable def ec83087_3808_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_118

@[reducible] noncomputable def ec83087_3808_1_121 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_50 L (ec83087_3808_1_101 p)

@[reducible] noncomputable def ec83087_3808_1_122 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_39 L (ec83087_3808_1_108 p)

@[reducible] noncomputable def ec83087_3808_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_120

@[reducible] noncomputable def ec83087_3808_1_124 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_122 p L)

@[reducible] noncomputable def ec83087_3808_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_123

@[reducible] noncomputable def ec83087_3808_1_126 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec83087_3808_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec83087_3808_1_9 (ec83087_3808_1_101 p) (ec83087_3808_1_54 p)

@[reducible] noncomputable def ec83087_3808_1_127 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_28) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_28 ec83087_3808_1_79 (ec83087_3808_1_69 L)

@[reducible] noncomputable def ec83087_3808_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_125

@[reducible] noncomputable def ec83087_3808_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_128

@[reducible] noncomputable def ec83087_3808_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_129

@[reducible] noncomputable def ec83087_3808_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_3808_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_3808_1_3 ec83087_3808_1_112 ec83087_3808_1_57

@[reducible] noncomputable def ec83087_3808_1_132 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)

@[reducible] noncomputable def ec83087_3808_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_130

@[reducible] noncomputable def ec83087_3808_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_136

@[reducible] noncomputable def ec83087_3808_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_140

@[reducible] noncomputable def ec83087_3808_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_141

@[reducible] noncomputable def ec83087_3808_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131

@[reducible] noncomputable def ec83087_3808_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142

@[reducible] noncomputable def ec83087_3808_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142

@[reducible] noncomputable def ec83087_3808_1_149 :
    Nat :=
  ec83087_3808_1_147 (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_150 :
    Nat :=
  ec83087_3808_1_148 (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_152 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3808_1_149

@[reducible] noncomputable def ec83087_3808_1_153 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_1

@[reducible] noncomputable def ec83087_3808_1_154 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_3808_1_149

@[reducible] noncomputable def ec83087_3808_1_155 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_3808_1_150

@[reducible] noncomputable def ec83087_3808_1_156 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_1

@[reducible] noncomputable def ec83087_3808_1_157 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_28

@[reducible] noncomputable def ec83087_3808_1_158 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_28

@[reducible] noncomputable def ec83087_3808_1_159 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 48251146958218108271034111)) ec83087_3808_1_152

@[reducible] noncomputable def ec83087_3808_1_160 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_40

@[reducible] noncomputable def ec83087_3808_1_161 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_40

@[reducible] noncomputable def ec83087_3808_1_163 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_3808_1_158

@[reducible] noncomputable def ec83087_3808_1_164 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3808_1_157

@[reducible] noncomputable def ec83087_3808_1_165 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_52

@[reducible] noncomputable def ec83087_3808_1_166 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_50 (ec83087_3808_1_121 p L) ec83087_3808_1_74

@[reducible] noncomputable def ec83087_3808_1_167 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_52

@[reducible] noncomputable def ec83087_3808_1_168 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_39 (ec83087_3808_1_121 p L) ec83087_3808_1_83

@[reducible] noncomputable def ec83087_3808_1_169 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_56

@[reducible] noncomputable def ec83087_3808_1_170 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3808_1_165

@[reducible] noncomputable def ec83087_3808_1_171 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_3808_1_167

@[reducible] noncomputable def ec83087_3808_1_172 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_56

@[reducible] noncomputable def ec83087_3808_1_173 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @Neg.neg Real Real.instNeg (ec83087_3808_1_166 p L)

@[reducible] noncomputable def ec83087_3808_1_174 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_63

@[reducible] noncomputable def ec83087_3808_1_175 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_63

@[reducible] noncomputable def ec83087_3808_1_176 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ Real.exp (ec83087_3808_1_173 p L)

@[reducible] noncomputable def ec83087_3808_1_177 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_65

@[reducible] noncomputable def ec83087_3808_1_178 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_65

@[reducible] noncomputable def ec83087_3808_1_179 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_176 p L)

@[reducible] noncomputable def ec83087_3808_1_180 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_66

@[reducible] noncomputable def ec83087_3808_1_181 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_66

@[reducible] noncomputable def ec83087_3808_1_182 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_73

@[reducible] noncomputable def ec83087_3808_1_183 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_73

@[reducible] noncomputable def ec83087_3808_1_184 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_80

@[reducible] noncomputable def ec83087_3808_1_185 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_80

@[reducible] noncomputable def ec83087_3808_1_186 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_86

@[reducible] noncomputable def ec83087_3808_1_187 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_86

@[reducible] noncomputable def ec83087_3808_1_188 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_95

@[reducible] noncomputable def ec83087_3808_1_189 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_95

@[reducible] noncomputable def ec83087_3808_1_191 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_97

@[reducible] noncomputable def ec83087_3808_1_192 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_97

@[reducible] noncomputable def ec83087_3808_1_193 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3808_1_192

@[reducible] noncomputable def ec83087_3808_1_194 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_98

@[reducible] noncomputable def ec83087_3808_1_195 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_3808_1_191

@[reducible] noncomputable def ec83087_3808_1_196 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_98

@[reducible] noncomputable def ec83087_3808_1_197 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_102

@[reducible] noncomputable def ec83087_3808_1_198 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_102

@[reducible] noncomputable def ec83087_3808_1_199 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_40 (ec83087_3808_1_113 p) (ec83087_3808_1_127 L)

@[reducible] noncomputable def ec83087_3808_1_200 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_105

@[reducible] noncomputable def ec83087_3808_1_201 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_105

@[reducible] noncomputable def ec83087_3808_1_203 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3808_1_200

@[reducible] noncomputable def ec83087_3808_1_204 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_3808_1_201

@[reducible] noncomputable def ec83087_3808_1_205 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_111

@[reducible] noncomputable def ec83087_3808_1_206 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_111

@[reducible] noncomputable def ec83087_3808_1_207 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_115

@[reducible] noncomputable def ec83087_3808_1_208 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_115

@[reducible] noncomputable def ec83087_3808_1_209 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_118

@[reducible] noncomputable def ec83087_3808_1_210 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_118

@[reducible] noncomputable def ec83087_3808_1_211 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_120

@[reducible] noncomputable def ec83087_3808_1_212 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_120

@[reducible] noncomputable def ec83087_3808_1_213 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_123

@[reducible] noncomputable def ec83087_3808_1_214 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_123

@[reducible] noncomputable def ec83087_3808_1_215 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_3808_1_212

@[reducible] noncomputable def ec83087_3808_1_216 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_3808_1_213

@[reducible] noncomputable def ec83087_3808_1_217 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_125

@[reducible] noncomputable def ec83087_3808_1_218 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_125

@[reducible] noncomputable def ec83087_3808_1_219 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_3808_1_217

@[reducible] noncomputable def ec83087_3808_1_220 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_128

@[reducible] noncomputable def ec83087_3808_1_221 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_128

@[reducible] noncomputable def ec83087_3808_1_222 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_52 ec83087_3808_1_15 (ec83087_3808_1_199 p L)

@[reducible] noncomputable def ec83087_3808_1_223 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_129

@[reducible] noncomputable def ec83087_3808_1_224 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_3808_1_220

@[reducible] noncomputable def ec83087_3808_1_225 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_129

@[reducible] noncomputable def ec83087_3808_1_226 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_130

@[reducible] noncomputable def ec83087_3808_1_227 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_130

@[reducible] noncomputable def ec83087_3808_1_228 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_136

@[reducible] noncomputable def ec83087_3808_1_229 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_136

@[reducible] noncomputable def ec83087_3808_1_230 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_3808_1_228

@[reducible] noncomputable def ec83087_3808_1_231 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_140

@[reducible] noncomputable def ec83087_3808_1_232 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_140

@[reducible] noncomputable def ec83087_3808_1_233 :
    Nat :=
  ec83087_3808_1_147 ec83087_3808_1_141

@[reducible] noncomputable def ec83087_3808_1_234 :
    Nat :=
  ec83087_3808_1_148 ec83087_3808_1_141

@[reducible] noncomputable def ec83087_3808_1_235 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_3808_1_234

@[reducible] noncomputable def ec83087_3808_1_236 :
    Nat :=
  Nat.add ec83087_3808_1_153 ec83087_3808_1_161

@[reducible] noncomputable def ec83087_3808_1_237 :
    Nat :=
  Nat.add ec83087_3808_1_155 ec83087_3808_1_164

@[reducible] noncomputable def ec83087_3808_1_238 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 700923689041919999406847)) ec83087_3808_1_237

@[reducible] noncomputable def ec83087_3808_1_239 :
    Nat :=
  Nat.add ec83087_3808_1_158 ec83087_3808_1_167

@[reducible] noncomputable def ec83087_3808_1_240 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21110172281733119978700799)) ec83087_3808_1_239

@[reducible] noncomputable def ec83087_3808_1_241 :
    Nat :=
  Nat.add ec83087_3808_1_169 ec83087_3808_1_160

@[reducible] noncomputable def ec83087_3808_1_242 :
    Nat :=
  ec83087_3808_1_2 ec83087_3808_1_241

@[reducible] noncomputable def ec83087_3808_1_243 :
    Nat :=
  Nat.add ec83087_3808_1_175 ec83087_3808_1_171

@[reducible] noncomputable def ec83087_3808_1_244 :
    Nat :=
  ec83087_3808_1_2 ec83087_3808_1_243

@[reducible] noncomputable def ec83087_3808_1_245 :
    Nat :=
  Nat.add ec83087_3808_1_188 ec83087_3808_1_154

@[reducible] noncomputable def ec83087_3808_1_248 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_56 (ec83087_3808_1_104 p) (ec83087_3808_1_222 p L)

@[reducible] noncomputable def ec83087_3808_1_249 :
    Nat :=
  Nat.add ec83087_3808_1_170 ec83087_3808_1_187

@[reducible] noncomputable def ec83087_3808_1_250 :
    Nat :=
  Nat.add ec83087_3808_1_197 ec83087_3808_1_154

@[reducible] noncomputable def ec83087_3808_1_251 :
    Nat :=
  Nat.add ec83087_3808_1_184 ec83087_3808_1_177

@[reducible] noncomputable def ec83087_3808_1_252 :
    Nat :=
  Nat.add ec83087_3808_1_163 ec83087_3808_1_195

@[reducible] noncomputable def ec83087_3808_1_253 :
    Nat :=
  Nat.add ec83087_3808_1_206 ec83087_3808_1_156

@[reducible] noncomputable def ec83087_3808_1_254 :
    Nat :=
  ec83087_3808_1_10 ec83087_3808_1_251

@[reducible] noncomputable def ec83087_3808_1_255 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 82461610475519999935999)) ec83087_3808_1_252

@[reducible] noncomputable def ec83087_3808_1_256 :
    Nat :=
  ec83087_3808_1_2 ec83087_3808_1_253

@[reducible] noncomputable def ec83087_3808_1_257 :
    Nat :=
  Nat.add ec83087_3808_1_189 ec83087_3808_1_182

@[reducible] noncomputable def ec83087_3808_1_258 :
    Nat :=
  ec83087_3808_1_5 ec83087_3808_1_257

@[reducible] noncomputable def ec83087_3808_1_260 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_63 ec83087_3808_1_19 (ec83087_3808_1_248 p L)

@[reducible] noncomputable def ec83087_3808_1_261 :
    Nat :=
  Nat.add ec83087_3808_1_193 ec83087_3808_1_186

@[reducible] noncomputable def ec83087_3808_1_262 :
    Nat :=
  Nat.add ec83087_3808_1_181 ec83087_3808_1_207

@[reducible] noncomputable def ec83087_3808_1_263 :
    Nat :=
  ec83087_3808_1_10 ec83087_3808_1_261

@[reducible] noncomputable def ec83087_3808_1_264 :
    Nat :=
  Nat.add ec83087_3808_1_214 ec83087_3808_1_174

@[reducible] noncomputable def ec83087_3808_1_265 :
    Nat :=
  ec83087_3808_1_7 ec83087_3808_1_262

@[reducible] noncomputable def ec83087_3808_1_266 :
    Nat :=
  Nat.add ec83087_3808_1_178 ec83087_3808_1_214

@[reducible] noncomputable def ec83087_3808_1_267 :
    Nat :=
  Nat.add ec83087_3808_1_231 ec83087_3808_1_154

@[reducible] noncomputable def ec83087_3808_1_268 :
    Nat :=
  Nat.add ec83087_3808_1_198 ec83087_3808_1_196

@[reducible] noncomputable def ec83087_3808_1_269 :
    Nat :=
  ec83087_3808_1_10 ec83087_3808_1_266

@[reducible] noncomputable def ec83087_3808_1_270 :
    Nat :=
  Nat.add ec83087_3808_1_194 ec83087_3808_1_201

@[reducible] noncomputable def ec83087_3808_1_271 :
    Nat :=
  ec83087_3808_1_8 ec83087_3808_1_268

@[reducible] noncomputable def ec83087_3808_1_272 :
    Nat :=
  ec83087_3808_1_8 ec83087_3808_1_270

@[reducible] noncomputable def ec83087_3808_1_273 :
    Nat :=
  Nat.add ec83087_3808_1_183 ec83087_3808_1_221

@[reducible] noncomputable def ec83087_3808_1_274 :
    Nat :=
  Nat.add ec83087_3808_1_223 ec83087_3808_1_180

@[reducible] noncomputable def ec83087_3808_1_275 :
    Nat :=
  ec83087_3808_1_5 ec83087_3808_1_273

@[reducible] noncomputable def ec83087_3808_1_276 :
    Nat :=
  ec83087_3808_1_7 ec83087_3808_1_274

@[reducible] noncomputable def ec83087_3808_1_277 :
    Nat :=
  Nat.add ec83087_3808_1_203 ec83087_3808_1_205

@[reducible] noncomputable def ec83087_3808_1_278 :
    Nat :=
  ec83087_3808_1_2 ec83087_3808_1_277

@[reducible] noncomputable def ec83087_3808_1_279 :
    Nat :=
  Nat.add ec83087_3808_1_208 ec83087_3808_1_210

@[reducible] noncomputable def ec83087_3808_1_280 :
    Nat :=
  ec83087_3808_1_7 ec83087_3808_1_279

@[reducible] noncomputable def ec83087_3808_1_281 :
    Nat :=
  Nat.add ec83087_3808_1_159 ec83087_3808_1_238

@[reducible] noncomputable def ec83087_3808_1_282 :
    Nat :=
  Nat.add ec83087_3808_1_216 ec83087_3808_1_211

@[reducible] noncomputable def ec83087_3808_1_283 :
    Nat :=
  Nat.add ec83087_3808_1_226 ec83087_3808_1_204

@[reducible] noncomputable def ec83087_3808_1_284 :
    Nat :=
  ec83087_3808_1_7 ec83087_3808_1_283

@[reducible] noncomputable def ec83087_3808_1_285 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7036724093911039999999)) ec83087_3808_1_282

@[reducible] noncomputable def ec83087_3808_1_287 :
    Nat :=
  Nat.add ec83087_3808_1_209 ec83087_3808_1_229

@[reducible] noncomputable def ec83087_3808_1_288 :
    Nat :=
  Nat.add ec83087_3808_1_224 ec83087_3808_1_218

@[reducible] noncomputable def ec83087_3808_1_289 :
    Nat :=
  ec83087_3808_1_7 ec83087_3808_1_287

@[reducible] noncomputable def ec83087_3808_1_290 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10737188863999)) ec83087_3808_1_288

@[reducible] noncomputable def ec83087_3808_1_291 :
    Nat :=
  Nat.add ec83087_3808_1_227 ec83087_3808_1_225

@[reducible] noncomputable def ec83087_3808_1_292 :
    Nat :=
  ec83087_3808_1_7 ec83087_3808_1_291

@[reducible] noncomputable def ec83087_3808_1_293 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_65 ec83087_3808_1_117 (ec83087_3808_1_260 p L)

@[reducible] noncomputable def ec83087_3808_1_294 :
    Nat :=
  Nat.add ec83087_3808_1_232 ec83087_3808_1_230

@[reducible] noncomputable def ec83087_3808_1_295 :
    Nat :=
  ec83087_3808_1_0 ec83087_3808_1_294

@[reducible] noncomputable def ec83087_3808_1_296 :
    Nat :=
  Nat.add ec83087_3808_1_249 ec83087_3808_1_185

@[reducible] noncomputable def ec83087_3808_1_297 :
    Nat :=
  ec83087_3808_1_10 ec83087_3808_1_296

@[reducible] noncomputable def ec83087_3808_1_298 :
    Nat :=
  Nat.add ec83087_3808_1_172 ec83087_3808_1_264

@[reducible] noncomputable def ec83087_3808_1_299 :
    Nat :=
  Nat.add ec83087_3808_1_236 ec83087_3808_1_233

@[reducible] noncomputable def ec83087_3808_1_300 :
    Nat :=
  ec83087_3808_1_2 ec83087_3808_1_298

@[reducible] noncomputable def ec83087_3808_1_301 :
    Nat :=
  ec83087_3808_1_2 ec83087_3808_1_299

@[reducible] noncomputable def ec83087_3808_1_302 :
    Nat :=
  Nat.add ec83087_3808_1_215 ec83087_3808_1_245

@[reducible] noncomputable def ec83087_3808_1_303 :
    Nat :=
  ec83087_3808_1_5 ec83087_3808_1_302

@[reducible] noncomputable def ec83087_3808_1_304 :
    Nat :=
  Nat.add ec83087_3808_1_219 ec83087_3808_1_250

@[reducible] noncomputable def ec83087_3808_1_305 :
    Nat :=
  ec83087_3808_1_8 ec83087_3808_1_304

@[reducible] noncomputable def ec83087_3808_1_306 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_66 (ec83087_3808_1_114 p) (ec83087_3808_1_293 p L)

@[reducible] noncomputable def ec83087_3808_1_307 :
    Nat :=
  Nat.add ec83087_3808_1_235 ec83087_3808_1_267

@[reducible] noncomputable def ec83087_3808_1_308 :
    Nat :=
  ec83087_3808_1_0 ec83087_3808_1_307

@[reducible] noncomputable def ec83087_3808_1_309 :
    Nat :=
  Nat.add ec83087_3808_1_244 ec83087_3808_1_254

@[reducible] noncomputable def ec83087_3808_1_310 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_73 (ec83087_3808_1_96 p) (ec83087_3808_1_306 p L)

@[reducible] noncomputable def ec83087_3808_1_311 :
    Nat :=
  Nat.add ec83087_3808_1_255 ec83087_3808_1_269

@[reducible] noncomputable def ec83087_3808_1_312 :
    Nat :=
  Nat.add ec83087_3808_1_258 ec83087_3808_1_271

@[reducible] noncomputable def ec83087_3808_1_313 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_80 ec83087_3808_1_18 (ec83087_3808_1_310 p L)

@[reducible] noncomputable def ec83087_3808_1_314 :
    Nat :=
  Nat.add ec83087_3808_1_295 ec83087_3808_1_242

@[reducible] noncomputable def ec83087_3808_1_315 :
    Nat :=
  Nat.add ec83087_3808_1_275 ec83087_3808_1_272

@[reducible] noncomputable def ec83087_3808_1_316 :
    Nat :=
  Nat.add ec83087_3808_1_265 ec83087_3808_1_281

@[reducible] noncomputable def ec83087_3808_1_317 :
    Nat :=
  Nat.add ec83087_3808_1_278 ec83087_3808_1_276

@[reducible] noncomputable def ec83087_3808_1_318 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_86 ec83087_3808_1_16 (ec83087_3808_1_313 p L)

@[reducible] noncomputable def ec83087_3808_1_319 :
    Nat :=
  Nat.add ec83087_3808_1_280 ec83087_3808_1_285

@[reducible] noncomputable def ec83087_3808_1_320 :
    Nat :=
  Nat.add ec83087_3808_1_300 ec83087_3808_1_256

@[reducible] noncomputable def ec83087_3808_1_321 :
    Nat :=
  Nat.add ec83087_3808_1_297 ec83087_3808_1_263

@[reducible] noncomputable def ec83087_3808_1_322 :
    Nat :=
  Nat.add ec83087_3808_1_289 ec83087_3808_1_284

@[reducible] noncomputable def ec83087_3808_1_323 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_95 (ec83087_3808_1_82 p) (ec83087_3808_1_318 p L)

@[reducible] noncomputable def ec83087_3808_1_324 :
    Nat :=
  Nat.add ec83087_3808_1_290 ec83087_3808_1_292

@[reducible] noncomputable def ec83087_3808_1_325 :
    Nat :=
  Nat.add ec83087_3808_1_240 ec83087_3808_1_309

@[reducible] noncomputable def ec83087_3808_1_326 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_97 ec83087_3808_1_13 (ec83087_3808_1_323 p L)

@[reducible] noncomputable def ec83087_3808_1_327 :
    Nat :=
  Nat.add ec83087_3808_1_303 ec83087_3808_1_305

@[reducible] noncomputable def ec83087_3808_1_328 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_98 (ec83087_3808_1_94 p) (ec83087_3808_1_326 p L)

@[reducible] noncomputable def ec83087_3808_1_329 :
    Nat :=
  Nat.add ec83087_3808_1_308 ec83087_3808_1_301

@[reducible] noncomputable def ec83087_3808_1_330 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_102 (ec83087_3808_1_84 p) (ec83087_3808_1_328 p L)

@[reducible] noncomputable def ec83087_3808_1_332 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_105 (ec83087_3808_1_17 p) (ec83087_3808_1_330 p L)

@[reducible] noncomputable def ec83087_3808_1_333 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_111 (ec83087_3808_1_77 p) (ec83087_3808_1_332 p L)

@[reducible] noncomputable def ec83087_3808_1_334 :
    Nat :=
  Nat.add ec83087_3808_1_312 ec83087_3808_1_317

@[reducible] noncomputable def ec83087_3808_1_335 :
    Nat :=
  Nat.add ec83087_3808_1_321 ec83087_3808_1_311

@[reducible] noncomputable def ec83087_3808_1_336 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_115 (ec83087_3808_1_179 p L) (ec83087_3808_1_333 p L)

@[reducible] noncomputable def ec83087_3808_1_337 :
    Nat :=
  Nat.add ec83087_3808_1_322 ec83087_3808_1_314

@[reducible] noncomputable def ec83087_3808_1_338 :
    Nat :=
  Nat.add ec83087_3808_1_319 ec83087_3808_1_324

@[reducible] noncomputable def ec83087_3808_1_339 :
    Nat :=
  Nat.add ec83087_3808_1_315 ec83087_3808_1_327

@[reducible] noncomputable def ec83087_3808_1_340 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_118 (ec83087_3808_1_173 p L) (ec83087_3808_1_336 p L)

@[reducible] noncomputable def ec83087_3808_1_341 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_120 (ec83087_3808_1_93 p) (ec83087_3808_1_340 p L)

@[reducible] noncomputable def ec83087_3808_1_342 :
    Nat :=
  Nat.add ec83087_3808_1_320 ec83087_3808_1_329

@[reducible] noncomputable def ec83087_3808_1_343 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_123 (ec83087_3808_1_38 p) (ec83087_3808_1_341 p L)

@[reducible] noncomputable def ec83087_3808_1_344 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_125 (ec83087_3808_1_92 p) (ec83087_3808_1_343 p L)

@[reducible] noncomputable def ec83087_3808_1_345 :
    Nat :=
  Nat.add ec83087_3808_1_316 ec83087_3808_1_334

@[reducible] noncomputable def ec83087_3808_1_346 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_128 (ec83087_3808_1_42 p) (ec83087_3808_1_344 p L)

@[reducible] noncomputable def ec83087_3808_1_347 :
    Nat :=
  Nat.add ec83087_3808_1_325 ec83087_3808_1_335

@[reducible] noncomputable def ec83087_3808_1_348 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_129 (ec83087_3808_1_91 p) (ec83087_3808_1_346 p L)

@[reducible] noncomputable def ec83087_3808_1_349 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_130 (ec83087_3808_1_76 p) (ec83087_3808_1_348 p L)

@[reducible] noncomputable def ec83087_3808_1_350 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_136 (ec83087_3808_1_168 p L) (ec83087_3808_1_349 p L)

@[reducible] noncomputable def ec83087_3808_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_140 (ec83087_3808_1_122 p L) (ec83087_3808_1_350 p L)

@[reducible] noncomputable def ec83087_3808_1_353 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_141 (ec83087_3808_1_124 p L) (ec83087_3808_1_351 p L)

@[reducible] noncomputable def ec83087_3808_1_355 :
    Nat :=
  Nat.add ec83087_3808_1_338 ec83087_3808_1_337

@[reducible] noncomputable def ec83087_3808_1_360 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)

@[reducible] noncomputable def ec83087_3808_1_372 :
    Nat :=
  Nat.add ec83087_3808_1_339 ec83087_3808_1_342

@[reducible] noncomputable def ec83087_3808_1_373 :
    Nat :=
  Nat.add ec83087_3808_1_345 ec83087_3808_1_355

@[reducible] noncomputable def ec83087_3808_1_374 :
    Nat :=
  Nat.add ec83087_3808_1_347 ec83087_3808_1_372

@[reducible] noncomputable def ec83087_3808_1_652 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_176 p L

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_8 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_28 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_43 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_44 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_53 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (L : Real) → Fintype (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.ABC.Effective.Params.s p) L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.ABC.Effective.Params.s p) L

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_14

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_4450_1_23

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_17

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_16

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec83087_4450_1_14

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_65 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_11 (OAI.NumberTheory.ABC.Effective.Params.k p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec83087_4450_1_36

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec83087_4450_1_2

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_11 (OAI.NumberTheory.ABC.Effective.Params.q p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec83087_4450_1_4

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_73 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_11 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_5

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec83087_4450_1_20

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_4450_1_33

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_4450_1_35

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_4450_1_13

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec83087_4450_1_31

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_4450_1_12

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_4450_1_25

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_4450_1_38

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_4450_1_18

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_4450_1_24

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_4450_1_34

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_90 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_4450_1_5

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_85

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_86

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_56

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_56

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_75

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_88

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_85

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_67

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_109 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec83087_4450_1_43 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_60

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_60

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_75

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_72

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_72

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_86

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_88

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_69

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_69

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_67

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_4450_1_79

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_4450_1_76

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_4450_1_78

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_4450_1_83

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_127 :
    Nat :=
  ec83087_4450_1_118 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec83087_4450_1_81

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_129 :
    Nat :=
  ec83087_4450_1_95 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_130 :
    Nat :=
  ec83087_4450_1_117 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_131 :
    Nat :=
  ec83087_4450_1_114 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_63

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_133 :
    Nat :=
  ec83087_4450_1_113 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_134 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec83087_4450_1_56

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_4450_1_82

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_136 :
    Nat :=
  ec83087_4450_1_102 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_137 :
    Nat :=
  ec83087_4450_1_112 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_56

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_139 :
    Nat :=
  ec83087_4450_1_115 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_140 :
    Nat :=
  ec83087_4450_1_111 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_141 :
    Nat :=
  ec83087_4450_1_93 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_142 :
    Nat :=
  ec83087_4450_1_99 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_143 :
    Nat :=
  ec83087_4450_1_120 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_61

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_145 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_65 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_146 :
    Nat :=
  ec83087_4450_1_103 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_148 :
    Nat :=
  ec83087_4450_1_101 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_149 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_71 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_4450_1_87

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_151 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_4450_1_74

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_153 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_74

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_156 :
    Nat :=
  ec83087_4450_1_104 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_123

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_154

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_124

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_124

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_128

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_123

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_126

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_135

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_138

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_128

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_138

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_135

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_126

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_154

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_144

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_185 :
    Nat :=
  ec83087_4450_1_114 ec83087_4450_1_4

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_186 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_4450_1_127

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_187 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_4450_1_148

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_188 :
    Nat :=
  ec83087_4450_1_112 ec83087_4450_1_20

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_190 :
    Nat :=
  ec83087_4450_1_173 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_191 :
    Nat :=
  ec83087_4450_1_104 ec83087_4450_1_36

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_192 :
    Nat :=
  ec83087_4450_1_172 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_194 :
    Nat :=
  ec83087_4450_1_160 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_195 :
    Nat :=
  ec83087_4450_1_117 ec83087_4450_1_34

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_196 :
    Nat :=
  ec83087_4450_1_103 ec83087_4450_1_38

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_198 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_4450_1_153 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_200 :
    Nat :=
  ec83087_4450_1_119 ec83087_4450_1_2

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_201 :
    Nat :=
  ec83087_4450_1_159 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_203 :
    Nat :=
  ec83087_4450_1_167 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_205 :
    Nat :=
  ec83087_4450_1_162 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_206 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_4450_1_153 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_209 :
    Nat :=
  ec83087_4450_1_165 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_210 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_4450_1_141

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_211 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_137

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec83087_4450_1_47 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_214 :
    Nat :=
  ec83087_4450_1_93 ec83087_4450_1_38

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_215 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec83087_4450_1_43 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_216 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_133

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_4450_1_150

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_222 :
    Nat :=
  ec83087_4450_1_174 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_223 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_156

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_224 :
    Nat :=
  ec83087_4450_1_179 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_225 :
    Nat :=
  ec83087_4450_1_181 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_226 :
    Nat :=
  ec83087_4450_1_99 ec83087_4450_1_14

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_227 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_139

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_229 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @Fintype.card (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.ABC.Effective.Params.s p) L) (ec83087_4450_1_53 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_230 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_4450_1_153 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_231 :
    Nat :=
  ec83087_4450_1_118 ec83087_4450_1_2

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_232 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_130

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_4450_1_125

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_234 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec83087_4450_1_129

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_235 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_131

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_236 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_4450_1_145 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_237 :
    Nat :=
  ec83087_4450_1_157 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_238 :
    Nat :=
  ec83087_4450_1_97 ec83087_4450_1_14

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_239 :
    Nat :=
  ec83087_4450_1_111 ec83087_4450_1_23

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_241 :
    Nat :=
  ec83087_4450_1_178 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_243 :
    Nat :=
  ec83087_4450_1_175 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_244 :
    Nat :=
  ec83087_4450_1_171 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_132

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_246 :
    Nat :=
  ec83087_4450_1_110 ec83087_4450_1_23

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_247 :
    Nat :=
  ec83087_4450_1_115 ec83087_4450_1_18

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_248 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_4450_1_136

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec83087_4450_1_28 ec83087_4450_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_250 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_4450_1_143

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_233

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_233

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_221

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_221

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_257 :
    Nat :=
  Nat.mul (nat_lit 20493) ec83087_4450_1_194

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  ec83087_4450_1_8 ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_261 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_4450_1_200

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_262 :
    Nat :=
  ec83087_4450_1_175 ec83087_4450_1_14

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_263 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_4450_1_237

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_264 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_196

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_265 :
    Nat :=
  ec83087_4450_1_174 ec83087_4450_1_31

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_266 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_4450_1_209

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_267 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_4450_1_241

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_184

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_269 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_4450_1_238

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_270 :
    Nat :=
  ec83087_4450_1_252 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_271 :
    Nat :=
  ec83087_4450_1_251 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_272 :
    Nat :=
  ec83087_4450_1_181 ec83087_4450_1_5

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_273 :
    Nat :=
  ec83087_4450_1_254 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_222

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_277 :
    Nat :=
  ec83087_4450_1_179 ec83087_4450_1_25

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_278 :
    Nat :=
  ec83087_4450_1_159 ec83087_4450_1_5

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_279 :
    Nat :=
  ec83087_4450_1_171 ec83087_4450_1_25

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_280 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_239

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_282 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_226

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_245

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_285 :
    Nat :=
  ec83087_4450_1_255 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4671127667262995675452775291535130485166080))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_288 :
    Nat :=
  ec83087_4450_1_167 ec83087_4450_1_13

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_289 :
    Nat :=
  ec83087_4450_1_157 ec83087_4450_1_13

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_290 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_231

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_292 :
    Nat :=
  ec83087_4450_1_178 ec83087_4450_1_12

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_293 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_188

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_294 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_190

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_295 :
    Nat :=
  Nat.mul (nat_lit 5865) ec83087_4450_1_201

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_296 :
    Nat :=
  Nat.mul (nat_lit 5865) ec83087_4450_1_224

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_297 :
    Nat :=
  ec83087_4450_1_162 ec83087_4450_1_33

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_298 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_4450_1_246

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_299 :
    Nat :=
  ec83087_4450_1_173 ec83087_4450_1_14

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_300 :
    Nat :=
  ec83087_4450_1_172 ec83087_4450_1_12

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_302 :
    Nat :=
  ec83087_4450_1_160 ec83087_4450_1_33

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec83087_4450_1_232

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_305 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec83087_4450_1_211

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_308 :
    Nat :=
  ec83087_4450_1_6 ec83087_4450_1_223

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_309 :
    Nat :=
  ec83087_4450_1_3 ec83087_4450_1_235

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_310 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_4450_1_227

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_311 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_11 (ec83087_4450_1_229 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_315 :
    Nat :=
  ec83087_4450_1_167 ec83087_4450_1_79

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_316 :
    Nat :=
  ec83087_4450_1_255 ec83087_4450_1_24

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_317 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_270

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_318 :
    Nat :=
  ec83087_4450_1_252 ec83087_4450_1_35

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_319 :
    Nat :=
  ec83087_4450_1_159 ec83087_4450_1_74

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_320 :
    Nat :=
  ec83087_4450_1_178 ec83087_4450_1_82

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_283

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_322 :
    Nat :=
  Nat.mul (nat_lit 5865) ec83087_4450_1_278

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_323 :
    Nat :=
  ec83087_4450_1_165 ec83087_4450_1_81

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_324 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_4450_1_300

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_325 :
    Nat :=
  ec83087_4450_1_174 ec83087_4450_1_81

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_326 :
    Nat :=
  Nat.mul (nat_lit 12800) ec83087_4450_1_297

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_327 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_4450_1_273

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_328 :
    Nat :=
  ec83087_4450_1_162 ec83087_4450_1_76

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_329 :
    Nat :=
  Nat.mul (nat_lit 7) ec83087_4450_1_270

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_330 :
    Nat :=
  Nat.mul (nat_lit 439875) ec83087_4450_1_271

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_331 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_288

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_332 :
    Nat :=
  ec83087_4450_1_160 ec83087_4450_1_76

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_333 :
    Nat :=
  ec83087_4450_1_181 ec83087_4450_1_74

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_334 :
    Nat :=
  ec83087_4450_1_173 ec83087_4450_1_56

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_335 :
    Nat :=
  Nat.mul (nat_lit 20493) ec83087_4450_1_273

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_336 :
    Nat :=
  ec83087_4450_1_171 ec83087_4450_1_83

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_337 :
    Nat :=
  ec83087_4450_1_251 ec83087_4450_1_35

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_338 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_4450_1_302

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_339 :
    Nat :=
  ec83087_4450_1_254 ec83087_4450_1_24

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_268

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_341 :
    Nat :=
  ec83087_4450_1_172 ec83087_4450_1_82

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_342 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_4450_1_272

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_343 :
    Nat :=
  ec83087_4450_1_179 ec83087_4450_1_83

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_344 :
    Nat :=
  ec83087_4450_1_157 ec83087_4450_1_79

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_345 :
    Nat :=
  ec83087_4450_1_175 ec83087_4450_1_56

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_346 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_299

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_349 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec83087_4450_1_282

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_350 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec83087_4450_1_280

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_311 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_352 :
    Nat → Nat :=
  Nat.add ec83087_4450_1_346

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_353 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_303 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_354 :
    Nat :=
  ec83087_4450_1_39 ec83087_4450_1_290

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_355 :
    Nat :=
  ec83087_4450_1_6 ec83087_4450_1_275

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_356 :
    Nat :=
  ec83087_4450_1_252 ec83087_4450_1_78

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_340

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_358 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_4450_1_343

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_359 :
    Nat :=
  Nat.add ec83087_4450_1_337 (nat_lit 0)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_360 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_316

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_361 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_4450_1_333

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_363 :
    Nat :=
  ec83087_4450_1_255 ec83087_4450_1_87

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_321

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_365 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_4450_1_336

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_366 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_334

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_367 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_320

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_368 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_4450_1_341

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_369 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_325

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_370 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_4450_1_339

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_371 :
    Nat :=
  ec83087_4450_1_254 ec83087_4450_1_87

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_375 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec83087_4450_1_317

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_376 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_351 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_380 :
    Nat :=
  ec83087_4450_1_252 ec83087_4450_1_125

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_381 :
    Nat :=
  Nat.mul (nat_lit 64) ec83087_4450_1_356

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_382 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_303 (ec83087_4450_1_73 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_384 :
    Nat :=
  ec83087_4450_1_255 ec83087_4450_1_150

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_385 :
    Nat :=
  ec83087_4450_1_251 ec83087_4450_1_125

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_357

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_364

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_388 :
    Nat :=
  ec83087_4450_1_254 ec83087_4450_1_150

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_389 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec83087_4450_1_359

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec83087_4450_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec83087_4450_1_36 ec83087_4450_1_45 ec83087_4450_1_204

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec83087_4450_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec83087_4450_1_31 ec83087_4450_1_42 ec83087_4450_1_212

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_14) :=
  ec83087_4450_1_64 ec83087_4450_1_47 ec83087_4450_1_249

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_393 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_353 p ec83087_4450_1_77

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_394 :
    Nat :=
  Nat.mul (nat_lit 1280) ec83087_4450_1_384

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_395 :
    Nat :=
  Nat.add ec83087_4450_1_216 ec83087_4450_1_185

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_396 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_353 p ec83087_4450_1_91

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_387

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_398 :
    Nat :=
  Nat.add ec83087_4450_1_298 ec83087_4450_1_140

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_399 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_353 p ec83087_4450_1_89

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_400 :
    Nat :=
  Nat.add ec83087_4450_1_248 ec83087_4450_1_195

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_401 :
    Nat :=
  Nat.add ec83087_4450_1_269 ec83087_4450_1_142

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_404 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_4450_1_385

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_406 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_147 (ec83087_4450_1_311 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_407 :
    Nat :=
  Nat.mul (nat_lit 64) ec83087_4450_1_380

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_408 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_303 (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_4450_1_55

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_386

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_410 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_353 p ec83087_4450_1_57

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_411 :
    Nat :=
  Nat.add ec83087_4450_1_234 ec83087_4450_1_247

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_412 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_353 p ec83087_4450_1_68

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_413 :
    Nat :=
  Nat.add ec83087_4450_1_250 ec83087_4450_1_191

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_4450_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_4450_1_12 ec83087_4450_1_106 ec83087_4450_1_208

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_4450_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_4450_1_24 ec83087_4450_1_47 ec83087_4450_1_284

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_4450_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec83087_4450_1_33 ec83087_4450_1_48 ec83087_4450_1_301

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_417 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_412 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_418 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_399 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_419 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_393 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_420 :
    Nat :=
  Nat.add ec83087_4450_1_243 ec83087_4450_1_262

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_397

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_422 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_396 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_423 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec83087_4450_1_59))))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_424 :
    Nat :=
  Nat.add ec83087_4450_1_187 ec83087_4450_1_293

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_425 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_408 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_426 :
    Nat :=
  Nat.add ec83087_4450_1_261 ec83087_4450_1_186

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_409

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_428 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_410 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_430 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_303 (ec83087_4450_1_65 p) ec83087_4450_1_58

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_431 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_10 (ec83087_4450_1_399 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_432 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_382 p ec83087_4450_1_62

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_433 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_382 p ec83087_4450_1_66

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_434 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_382 p ec83087_4450_1_80

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_436 :
    Nat :=
  Nat.add ec83087_4450_1_319 ec83087_4450_1_225

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_437 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_4450_1_423

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_438 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_4450_1_423

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_439 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_4450_1_434 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_427

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_442 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec83087_4450_1_423

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_443 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_4450_1_430 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_421

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_445 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_4450_1_423

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_4450_1_423

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_450 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_434 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_451 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_433 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_452 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_431 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_4450_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_4450_1_35 ec83087_4450_1_169 ec83087_4450_1_258

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_454 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_430 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_455 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_432 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_456 :
    Nat :=
  Nat.add ec83087_4450_1_289 ec83087_4450_1_315

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_444

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_459 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_443 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_460 :
    Nat :=
  Nat.add ec83087_4450_1_263 ec83087_4450_1_331

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_461 :
    Nat :=
  Nat.add ec83087_4450_1_278 ec83087_4450_1_333

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_464 :
    Nat :=
  Nat.add ec83087_4450_1_266 ec83087_4450_1_323

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_441

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_467 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_439 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_476 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec83087_4450_1_450 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_477 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_454 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_478 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) (nat_lit 1) (ec83087_4450_1_417 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31374352355648677618359019277449953280))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_479 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_450 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_458

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_483 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec83087_4450_1_433 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_466

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_487 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_11 (ec83087_4450_1_152 (ec83087_4450_1_229 p L) (ec83087_4450_1_207 m ν))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_491 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec83087_4450_1_451 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec83087_4450_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec83087_4450_1_81 ec83087_4450_1_45 ec83087_4450_1_391

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_493 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ Real.log (ec83087_4450_1_487 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_495 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_451 p) ec83087_4450_1_49

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_480

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_500 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_485

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_501 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_28 (ec83087_4450_1_451 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_507 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_487 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_496

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_4450_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_4450_1_87 ec83087_4450_1_42 ec83087_4450_1_415

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_510 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_434 p) ec83087_4450_1_166

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_511 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_406 p L (ec83087_4450_1_306 m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_500

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_514 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_430 p) ec83087_4450_1_166

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_4450_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec83087_4450_1_76 ec83087_4450_1_45 ec83087_4450_1_416

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_516 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_507 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_521 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_511 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_508

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_513

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_527 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_406 p L (ec83087_4450_1_362 m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_528 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_199 ec83087_4450_1_106 (ec83087_4450_1_399 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_524

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec83087_4450_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec83087_4450_1_2 ec83087_4450_1_423 ec83087_4450_1_217

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_523

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_534 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_147 ec83087_4450_1_106 (ec83087_4450_1_431 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_536 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec83087_4450_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec83087_4450_1_4 (ec83087_4450_1_428 p) (ec83087_4450_1_215 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_539 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_527 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_532

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_530

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_543 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_16 (ec83087_4450_1_419 p) ec83087_4450_1_287

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_544 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_4450_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_4450_1_13 ec83087_4450_1_423 ec83087_4450_1_291

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec83087_4450_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec83087_4450_1_20 ec83087_4450_1_423 ec83087_4450_1_274

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_4450_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec83087_4450_1_38 ec83087_4450_1_423 ec83087_4450_1_286

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_547 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_17 ec83087_4450_1_106 (ec83087_4450_1_478 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_549 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_534 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_555 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_64 ec83087_4450_1_49 (ec83087_4450_1_501 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_542

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_541

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_565 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_4450_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_4450_1_25 (ec83087_4450_1_450 p) ec83087_4450_1_281

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_568 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_559

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_561

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_575 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_4450_1_23) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec83087_4450_1_23 (ec83087_4450_1_153 p) (ec83087_4450_1_491 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_577 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_578 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_581 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_584 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_586 :
    Nat :=
  ec83087_4450_1_581 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_574

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_588 :
    Nat :=
  ec83087_4450_1_584 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  ec83087_4450_1_8 ec83087_4450_1_556 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_595 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_4450_1_150) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_4450_1_150 ec83087_4450_1_45 ec83087_4450_1_509

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_598 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_602 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_17

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_587

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_605 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_17

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_606 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_147 (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_607 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_4450_1_602

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_608 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_4450_1_605

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_610 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_4450_1_605

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_611 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_604

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_612 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_61

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_613 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_605

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_614 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_61

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_615 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_147 ec83087_4450_1_403 (ec83087_4450_1_433 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_616 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_606 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_617 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_619 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_4450_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_4450_1_79 ec83087_4450_1_47 ec83087_4450_1_544

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_620 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_147 ec83087_4450_1_405 (ec83087_4450_1_432 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_623 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_4450_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_4450_1_82 ec83087_4450_1_423 ec83087_4450_1_414

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_611

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_626 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_144

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_627 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_144

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_629 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_620 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_630 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7843588088912169403313426686715363327)) ec83087_4450_1_613

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_631 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_633 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_184

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_624

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_636 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_184

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_637 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_4450_1_627

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_639 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_626

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_640 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_303 (ec83087_4450_1_528 p) ec83087_4450_1_62

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_4450_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_643 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_268

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_644 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_268

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_645 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_640 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_647 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_4450_1_633

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_648 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_634

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_649 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_5) :=
  ec83087_4450_1_90 ec83087_4450_1_106 ec83087_4450_1_589

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_650 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_4450_1_83) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_4450_1_83 (ec83087_4450_1_153 p) (ec83087_4450_1_565 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_5) :=
  ec83087_4450_1_90 ec83087_4450_1_556 ec83087_4450_1_260

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_653 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_631 p) (ec83087_4450_1_0 L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_654 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_10 (ec83087_4450_1_640 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_659 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_340

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_660 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_340

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_648

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_665 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_4450_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_4450_1_78 (ec83087_4450_1_450 p) ec83087_4450_1_453

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_669 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_654 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_672 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_147 (ec83087_4450_1_615 p) L

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_676 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_4450_1_659

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_681 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_357

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_685 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_4450_1_660

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_661

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_688 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_357

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_689 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_691 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_672 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_698 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_4450_1_681

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_687

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_700 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_386

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_702 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_386

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_703 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_705 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_409

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_706 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_699

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_707 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_409

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_709 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_427

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_710 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_427

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_714 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_28 (ec83087_4450_1_691 p L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_706

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_716 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_720 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_63 ec83087_4450_1_423 (ec83087_4450_1_543 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_721 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_61 (ec83087_4450_1_419 p) (ec83087_4450_1_547 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_722 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_441

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_715

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_724 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_441

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_725 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_74) :=
  ec83087_4450_1_151 ec83087_4450_1_42 ec83087_4450_1_649

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_726 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_4450_1_709

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_730 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_466

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_731 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_466

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_723

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_734 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_4450_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_151 (ec83087_4450_1_153 p) ec83087_4450_1_652

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_733

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_736 :
    Nat :=
  Nat.mul (nat_lit 200) ec83087_4450_1_730

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_737 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_485

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_738 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_485

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_739 :
    Nat :=
  Nat.mul (nat_lit 101) ec83087_4450_1_731

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_741 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_735

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_742 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_500

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_743 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_500

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_745 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_513

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_746 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_513

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_747 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_741

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_752 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec83087_4450_1_193 ec83087_4450_1_725

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_754 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_524

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_755 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_524

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_757 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_747

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_758 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_759 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_760 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_530

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_762 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_4450_1_755

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_763 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_193 (ec83087_4450_1_734 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_765 :
    Nat :=
  ec83087_4450_1_758 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_766 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_530

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_768 :
    Nat :=
  ec83087_4450_1_759 (nat_lit 1)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_772 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_16

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_773 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_4450_1_768

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_774 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_16

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_775 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_542

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_776 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_4450_1_765

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_777 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_4450_1_768

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_778 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_542

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_779 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_4450_1_768

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_780 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_4450_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec83087_4450_1_34 (ec83087_4450_1_615 p) (ec83087_4450_1_483 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_781 :
    Nat :=
  ec83087_4450_1_581 ec83087_4450_1_559

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_782 :
    Nat :=
  ec83087_4450_1_584 ec83087_4450_1_559

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_783 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_63

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_784 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_63

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_785 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1167781916815748918673169449411364529863167)) ec83087_4450_1_779

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_786 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_132

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_787 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_132

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_788 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_4450_1_784

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_789 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_4450_1_783

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_791 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_4450_1_787

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_792 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_245

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_793 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_245

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_794 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_4450_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_4450_1_125 ec83087_4450_1_423 (ec83087_4450_1_665 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_795 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_4450_1_793

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_797 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_283

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_800 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_801 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_283

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_802 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_4450_1_792

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_803 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_4450_1_801

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_804 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_321

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_805 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_321

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_808 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_364

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_809 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_4450_1_805

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_810 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_364

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_811 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_387

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_812 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_387

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_814 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_397

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_815 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_397

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_816 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_134 (ec83087_4450_1_631 p) (ec83087_4450_1_555 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_817 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_144 ec83087_4450_1_423 (ec83087_4450_1_721 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_820 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_828 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_421

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_829 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_421

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_830 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_132 (ec83087_4450_1_450 p) (ec83087_4450_1_720 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_831 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_444

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_832 :
    Nat :=
  Nat.add ec83087_4450_1_639 ec83087_4450_1_608

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_833 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_444

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_834 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_458

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_835 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_458

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_836 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143)) ec83087_4450_1_832

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_837 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_480

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_839 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_4450_1_834

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_840 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_480

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_845 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_197 (ec83087_4450_1_816 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_848 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_4450_1_837

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_849 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_496

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_851 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_508

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_852 :
    Nat :=
  Nat.add ec83087_4450_1_700 ec83087_4450_1_610

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_853 :
    Nat :=
  Nat.add ec83087_4450_1_607 ec83087_4450_1_700

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_854 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_508

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_855 :
    Nat :=
  Nat.add ec83087_4450_1_676 ec83087_4450_1_636

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_856 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_523

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_858 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_147 (ec83087_4450_1_620 p) (ec83087_4450_1_654 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_859 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_523

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_860 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 425201762303999998)) ec83087_4450_1_853

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_861 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_858 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_862 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_532

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_863 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_532

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_864 :
    Nat :=
  ec83087_4450_1_19 ec83087_4450_1_855

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_865 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_541

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_866 :
    Nat :=
  Nat.add ec83087_4450_1_722 ec83087_4450_1_610

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_867 :
    Nat :=
  Nat.add ec83087_4450_1_702 ec83087_4450_1_643

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_868 :
    Nat :=
  Nat.add ec83087_4450_1_588 ec83087_4450_1_739

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_869 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_541

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_870 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_561

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_871 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_868

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_872 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_245 (ec83087_4450_1_153 p) (ec83087_4450_1_830 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_873 :
    Nat :=
  ec83087_4450_1_9 ec83087_4450_1_867

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_875 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_574

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_876 :
    Nat :=
  Nat.add ec83087_4450_1_736 ec83087_4450_1_612

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_877 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_574

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_878 :
    Nat :=
  Nat.add ec83087_4450_1_644 ec83087_4450_1_710

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_880 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_64 (ec83087_4450_1_631 p) (ec83087_4450_1_714 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_881 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_587

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_882 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_587

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_883 :
    Nat :=
  ec83087_4450_1_9 ec83087_4450_1_878

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_884 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_876

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_885 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_604

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_886 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_604

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_889 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_611

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_890 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_611

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_891 :
    Nat :=
  Nat.add ec83087_4450_1_726 ec83087_4450_1_688

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_893 :
    Nat :=
  Nat.add ec83087_4450_1_754 ec83087_4450_1_627

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_894 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_624

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_895 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_624

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_896 :
    Nat :=
  Nat.add ec83087_4450_1_782 ec83087_4450_1_586

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_897 :
    Nat :=
  Nat.add ec83087_4450_1_745 ec83087_4450_1_637

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_898 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42520176230399)) ec83087_4450_1_891

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_899 :
    Nat :=
  Nat.add ec83087_4450_1_724 ec83087_4450_1_705

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_900 :
    Nat :=
  Nat.add ec83087_4450_1_737 ec83087_4450_1_685

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_901 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_634

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_902 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_634

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_903 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_896

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_904 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec83087_4450_1_893

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_905 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_4450_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_134 (ec83087_4450_1_0 L) (ec83087_4450_1_880 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_906 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_648

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_907 :
    Nat :=
  Nat.add ec83087_4450_1_707 ec83087_4450_1_731

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_908 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_648

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_909 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_184 (ec83087_4450_1_450 p) (ec83087_4450_1_817 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_910 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_900

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_911 :
    Nat :=
  ec83087_4450_1_37 ec83087_4450_1_899

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_912 :
    Nat :=
  Nat.mul (nat_lit 200) ec83087_4450_1_906

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_913 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_661

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_914 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_4450_1_908

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_915 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_661

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_916 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_4450_1_908

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_917 :
    Nat :=
  ec83087_4450_1_37 ec83087_4450_1_907

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_918 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_687

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_919 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_4450_1_915

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_920 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_687

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_921 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_699

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_923 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_699

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_925 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_706

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_926 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_197 (ec83087_4450_1_905 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_927 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_706

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_933 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_715

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_934 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_715

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_935 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_723

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_936 :
    Nat :=
  Nat.add ec83087_4450_1_738 ec83087_4450_1_743

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_937 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_723

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_938 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_733

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_939 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_733

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_940 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_735

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_941 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_735

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_942 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_741

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_943 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_741

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_944 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_4450_1_940

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_945 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_747

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_946 :
    Nat :=
  ec83087_4450_1_759 ec83087_4450_1_747

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_947 :
    Nat :=
  Nat.add ec83087_4450_1_742 ec83087_4450_1_762

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_948 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_4450_1_945

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_949 :
    Nat :=
  Nat.add ec83087_4450_1_746 ec83087_4450_1_766

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_951 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_947

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_953 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_283 (ec83087_4450_1_454 p) (ec83087_4450_1_872 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_954 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_949

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_958 :
    Nat :=
  Nat.add ec83087_4450_1_647 ec83087_4450_1_852

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_959 :
    Nat :=
  Nat.add ec83087_4450_1_778 ec83087_4450_1_781

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_960 :
    Nat :=
  Nat.add ec83087_4450_1_789 ec83087_4450_1_777

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_961 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 352511)) ec83087_4450_1_960

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_963 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_268) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_268 (ec83087_4450_1_467 p) (ec83087_4450_1_909 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_965 :
    Nat :=
  Nat.add ec83087_4450_1_795 ec83087_4450_1_786

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_966 :
    Nat :=
  Nat.add ec83087_4450_1_614 ec83087_4450_1_897

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_967 :
    Nat :=
  Nat.add ec83087_4450_1_698 ec83087_4450_1_866

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_968 :
    Nat :=
  ec83087_4450_1_19 ec83087_4450_1_965

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_969 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_321 (ec83087_4450_1_145 p) (ec83087_4450_1_953 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_970 :
    Nat :=
  ec83087_4450_1_37 ec83087_4450_1_967

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_971 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_966

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_973 :
    Nat :=
  Nat.add ec83087_4450_1_903 ec83087_4450_1_630

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_974 :
    Nat :=
  Nat.add ec83087_4450_1_809 ec83087_4450_1_797

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_975 :
    Nat :=
  Nat.add ec83087_4450_1_811 ec83087_4450_1_802

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_976 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6330558456004607999)) ec83087_4450_1_974

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_977 :
    Nat :=
  Nat.add ec83087_4450_1_835 ec83087_4450_1_784

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_978 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_975

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_979 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_4450_1_977

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_980 :
    Nat :=
  Nat.add ec83087_4450_1_812 ec83087_4450_1_814

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_981 :
    Nat :=
  Nat.add ec83087_4450_1_848 ec83087_4450_1_788

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_982 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_340) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_340 (ec83087_4450_1_153 p) (ec83087_4450_1_963 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_983 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec83087_4450_1_981

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_984 :
    Nat :=
  Nat.add ec83087_4450_1_877 ec83087_4450_1_773

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_985 :
    Nat :=
  Nat.add ec83087_4450_1_886 ec83087_4450_1_773

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_986 :
    Nat :=
  Nat.add ec83087_4450_1_776 ec83087_4450_1_886

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_987 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63305584560046079999998)) ec83087_4450_1_986

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_988 :
    Nat :=
  Nat.add ec83087_4450_1_854 ec83087_4450_1_828

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_989 :
    Nat :=
  Nat.add ec83087_4450_1_894 ec83087_4450_1_773

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_990 :
    Nat :=
  Nat.add ec83087_4450_1_839 ec83087_4450_1_840

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_991 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_988

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_992 :
    Nat :=
  Nat.add ec83087_4450_1_881 ec83087_4450_1_804

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_994 :
    Nat :=
  Nat.add ec83087_4450_1_912 ec83087_4450_1_774

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_995 :
    Nat :=
  ec83087_4450_1_22 ec83087_4450_1_992

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_996 :
    Nat :=
  ec83087_4450_1_32 ec83087_4450_1_994

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_997 :
    Nat :=
  Nat.add ec83087_4450_1_849 ec83087_4450_1_856

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_998 :
    Nat :=
  Nat.add ec83087_4450_1_875 ec83087_4450_1_831

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1000 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_998

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1001 :
    Nat :=
  Nat.add ec83087_4450_1_775 ec83087_4450_1_936

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1002 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_1001

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1003 :
    Nat :=
  Nat.add ec83087_4450_1_863 ec83087_4450_1_865

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1004 :
    Nat :=
  Nat.add ec83087_4450_1_772 ec83087_4450_1_941

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1005 :
    Nat :=
  ec83087_4450_1_32 ec83087_4450_1_1004

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1006 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_357) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_357 (ec83087_4450_1_454 p) (ec83087_4450_1_982 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1007 :
    Nat :=
  Nat.add ec83087_4450_1_870 ec83087_4450_1_877

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1009 :
    Nat :=
  Nat.add ec83087_4450_1_833 ec83087_4450_1_921

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1010 :
    Nat :=
  Nat.add ec83087_4450_1_938 ec83087_4450_1_808

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1012 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2457599)) ec83087_4450_1_1007

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1013 :
    Nat :=
  Nat.add ec83087_4450_1_871 ec83087_4450_1_884

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1014 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1009

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1015 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1010

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1016 :
    Nat :=
  Nat.add ec83087_4450_1_851 ec83087_4450_1_914

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1017 :
    Nat :=
  Nat.add ec83087_4450_1_760 ec83087_4450_1_959

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1018 :
    Nat :=
  Nat.add ec83087_4450_1_885 ec83087_4450_1_882

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1019 :
    Nat :=
  ec83087_4450_1_29 ec83087_4450_1_1017

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1020 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1016

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1021 :
    Nat :=
  Nat.add ec83087_4450_1_948 ec83087_4450_1_810

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1022 :
    Nat :=
  ec83087_4450_1_22 ec83087_4450_1_1018

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1023 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_364) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_364 (ec83087_4450_1_645 p) (ec83087_4450_1_969 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1024 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1021

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1025 :
    Nat :=
  Nat.add ec83087_4450_1_829 ec83087_4450_1_946

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1026 :
    Nat :=
  Nat.add ec83087_4450_1_873 ec83087_4450_1_911

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1027 :
    Nat :=
  Nat.add ec83087_4450_1_895 ec83087_4450_1_890

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1028 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1025

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1029 :
    Nat :=
  Nat.add ec83087_4450_1_862 ec83087_4450_1_934

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1031 :
    Nat :=
  ec83087_4450_1_27 ec83087_4450_1_1027

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1033 :
    Nat :=
  Nat.add ec83087_4450_1_889 ec83087_4450_1_908

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1034 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1029

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1035 :
    Nat :=
  ec83087_4450_1_27 ec83087_4450_1_1033

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1036 :
    Nat :=
  Nat.add ec83087_4450_1_898 ec83087_4450_1_910

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1037 :
    Nat :=
  Nat.add ec83087_4450_1_902 ec83087_4450_1_916

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1038 :
    Nat :=
  Nat.add ec83087_4450_1_913 ec83087_4450_1_901

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1039 :
    Nat :=
  Nat.add ec83087_4450_1_869 ec83087_4450_1_942

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1040 :
    Nat :=
  ec83087_4450_1_7 ec83087_4450_1_1038

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1041 :
    Nat :=
  ec83087_4450_1_7 ec83087_4450_1_1037

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1042 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1039

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1043 :
    Nat :=
  Nat.add ec83087_4450_1_920 ec83087_4450_1_919

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1044 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1043

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1045 :
    Nat :=
  Nat.add ec83087_4450_1_925 ec83087_4450_1_918

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1046 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_386 (ec83087_4450_1_434 p) (ec83087_4450_1_1006 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1047 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1045

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1050 :
    Nat :=
  Nat.add ec83087_4450_1_951 ec83087_4450_1_904

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1051 :
    Nat :=
  Nat.add ec83087_4450_1_935 ec83087_4450_1_939

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1052 :
    Nat :=
  Nat.add ec83087_4450_1_946 ec83087_4450_1_927

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1053 :
    Nat :=
  Nat.add ec83087_4450_1_791 ec83087_4450_1_985

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1054 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1055 :
    Nat :=
  Nat.add ec83087_4450_1_917 ec83087_4450_1_958

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1056 :
    Nat :=
  Nat.add ec83087_4450_1_803 ec83087_4450_1_989

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1057 :
    Nat :=
  ec83087_4450_1_27 ec83087_4450_1_1056

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1059 :
    Nat :=
  Nat.add ec83087_4450_1_815 ec83087_4450_1_990

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1060 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1059

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1062 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1063 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_409) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_409 (ec83087_4450_1_459 p) (ec83087_4450_1_1046 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1064 :
    Nat :=
  Nat.add ec83087_4450_1_954 ec83087_4450_1_971

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1065 :
    Nat :=
  Nat.add ec83087_4450_1_937 ec83087_4450_1_980

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1066 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1065

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1067 :
    Nat :=
  Nat.add ec83087_4450_1_859 ec83087_4450_1_1003

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1069 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1067

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1070 :
    Nat :=
  Nat.add ec83087_4450_1_944 ec83087_4450_1_984

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1071 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_427 (ec83087_4450_1_145 p) (ec83087_4450_1_1063 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1072 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7372799)) ec83087_4450_1_1070

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1074 :
    Nat :=
  Nat.add ec83087_4450_1_836 ec83087_4450_1_1026

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1075 :
    Nat :=
  Nat.add ec83087_4450_1_923 ec83087_4450_1_997

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1076 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1075

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1077 :
    Nat :=
  Nat.add ec83087_4450_1_1047 ec83087_4450_1_785

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1078 :
    Nat :=
  Nat.add ec83087_4450_1_968 ec83087_4450_1_976

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1079 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1080 :
    Nat :=
  Nat.add ec83087_4450_1_864 ec83087_4450_1_1036

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1082 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_441) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_441 (ec83087_4450_1_430 p) (ec83087_4450_1_1071 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1083 :
    Nat :=
  Nat.add ec83087_4450_1_991 ec83087_4450_1_979

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1085 :
    Nat :=
  Nat.add ec83087_4450_1_883 ec83087_4450_1_1055

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1086 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1088 :
    Nat :=
  Nat.add ec83087_4450_1_933 ec83087_4450_1_1051

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1089 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_466) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_466 (ec83087_4450_1_43 p) (ec83087_4450_1_1082 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1090 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1088

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1091 :
    Nat :=
  Nat.add ec83087_4450_1_961 ec83087_4450_1_1040

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1092 :
    Nat :=
  Nat.add ec83087_4450_1_943 ec83087_4450_1_1052

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1093 :
    Nat :=
  Nat.add ec83087_4450_1_996 ec83087_4450_1_1000

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1094 :
    Nat :=
  Nat.add ec83087_4450_1_983 ec83087_4450_1_1020

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1095 :
    Nat :=
  ec83087_4450_1_30 ec83087_4450_1_1092

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1097 :
    Nat :=
  Nat.add ec83087_4450_1_860 ec83087_4450_1_1064

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1098 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1099 :
    Nat :=
  Nat.add ec83087_4450_1_1014 ec83087_4450_1_995

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1100 :
    Nat :=
  Nat.add ec83087_4450_1_1002 ec83087_4450_1_1019

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1101 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_485) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_485 (ec83087_4450_1_451 p) (ec83087_4450_1_1089 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1102 :
    Nat :=
  Nat.add ec83087_4450_1_1012 ec83087_4450_1_1022

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1103 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1104 :
    Nat :=
  Nat.add ec83087_4450_1_1015 ec83087_4450_1_1028

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1105 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_500 ec83087_4450_1_49 (ec83087_4450_1_1101 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1106 :
    Nat :=
  Nat.add ec83087_4450_1_1034 ec83087_4450_1_1042

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1107 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_496 (ec83087_4450_1_351 p L) (ec83087_4450_1_1103 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1108 :
    Nat :=
  Nat.add ec83087_4450_1_973 ec83087_4450_1_1074

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1109 :
    Nat :=
  Nat.add ec83087_4450_1_1041 ec83087_4450_1_1044

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1111 :
    Nat :=
  Nat.add ec83087_4450_1_1024 ec83087_4450_1_1060

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1112 :
    Nat :=
  Nat.add ec83087_4450_1_1076 ec83087_4450_1_987

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1113 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_513) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_513 (ec83087_4450_1_376 p L) (ec83087_4450_1_1105 p)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1114 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_508 (ec83087_4450_1_418 p) (ec83087_4450_1_1107 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1115 :
    Nat :=
  Nat.add ec83087_4450_1_1053 ec83087_4450_1_1057

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1116 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_524) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_524 ec83087_4450_1_47 (ec83087_4450_1_1113 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1117 :
    Nat :=
  Nat.add ec83087_4450_1_1013 ec83087_4450_1_1080

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1118 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_523) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_523 (ec83087_4450_1_383 m ν) (ec83087_4450_1_1114 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1119 :
    Nat :=
  Nat.add ec83087_4450_1_970 ec83087_4450_1_1100

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1122 :
    Nat :=
  Nat.add ec83087_4450_1_1005 ec83087_4450_1_1090

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1123 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_532 (ec83087_4450_1_108 m) (ec83087_4450_1_1118 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1124 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_530) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_530 (ec83087_4450_1_691 p L) (ec83087_4450_1_1116 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1125 :
    Nat :=
  Nat.add ec83087_4450_1_1050 ec83087_4450_1_1085

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1126 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_541) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_541 (ec83087_4450_1_92 ν) (ec83087_4450_1_1123 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1127 :
    Nat :=
  Nat.add ec83087_4450_1_978 ec83087_4450_1_1111

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1128 :
    Nat :=
  Nat.add ec83087_4450_1_1095 ec83087_4450_1_1066

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1129 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_561) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_561 (ec83087_4450_1_393 p) (ec83087_4450_1_1126 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1130 :
    Nat :=
  Nat.add ec83087_4450_1_1031 ec83087_4450_1_1109

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1131 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_542 (ec83087_4450_1_631 p) (ec83087_4450_1_1124 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1132 :
    Nat :=
  Nat.add ec83087_4450_1_1077 ec83087_4450_1_1091

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1133 :
    Nat :=
  Nat.add ec83087_4450_1_1093 ec83087_4450_1_1078

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1134 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_559) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_559 (ec83087_4450_1_0 L) (ec83087_4450_1_1131 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1135 :
    Nat :=
  Nat.add ec83087_4450_1_1083 ec83087_4450_1_1094

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1136 :
    Nat :=
  Nat.add ec83087_4450_1_1035 ec83087_4450_1_1115

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1137 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_574) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_574 (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_1129 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1141 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1152 :
    Nat :=
  Nat.add ec83087_4450_1_1069 ec83087_4450_1_1112

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1153 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_587) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_587 (ec83087_4450_1_467 p) (ec83087_4450_1_1137 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1155 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_604 (ec83087_4450_1_434 p) (ec83087_4450_1_1153 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1156 :
    Nat :=
  Nat.add ec83087_4450_1_1072 ec83087_4450_1_1122

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1157 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_611) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_611 (ec83087_4450_1_459 p) (ec83087_4450_1_1155 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1158 :
    Nat :=
  Nat.add ec83087_4450_1_1119 ec83087_4450_1_1097

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1159 :
    Nat :=
  Nat.add ec83087_4450_1_1108 ec83087_4450_1_1117

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1160 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_624 (ec83087_4450_1_430 p) (ec83087_4450_1_1157 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1161 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_634) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_634 (ec83087_4450_1_422 p) (ec83087_4450_1_1160 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1162 :
    Nat :=
  Nat.add ec83087_4450_1_1104 ec83087_4450_1_1127

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1164 :
    Nat :=
  Nat.add ec83087_4450_1_1102 ec83087_4450_1_1130

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1165 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_648) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_648 (ec83087_4450_1_43 p) (ec83087_4450_1_1161 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1167 :
    Nat :=
  Nat.add ec83087_4450_1_1099 ec83087_4450_1_1136

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1168 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_661) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_661 (ec83087_4450_1_44 p) (ec83087_4450_1_1165 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1169 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_687) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_687 (ec83087_4450_1_425 p) (ec83087_4450_1_1168 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1170 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_699) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_699 (ec83087_4450_1_539 p L m ν) (ec83087_4450_1_1169 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1171 :
    Nat :=
  Nat.add ec83087_4450_1_1106 ec83087_4450_1_1156

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1173 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_706) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_706 (ec83087_4450_1_149 p) (ec83087_4450_1_1170 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1177 :
    Nat :=
  Nat.add ec83087_4450_1_1128 ec83087_4450_1_1152

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1178 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_715) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_715 (ec83087_4450_1_861 p) (ec83087_4450_1_1173 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1180 :
    Nat :=
  Nat.add ec83087_4450_1_1125 ec83087_4450_1_1158

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1181 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1182 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_733 (ec83087_4450_1_669 p) (ec83087_4450_1_1181 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1183 :
    Nat :=
  Nat.add ec83087_4450_1_1133 ec83087_4450_1_1162

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1184 :
    Nat :=
  Nat.add ec83087_4450_1_1132 ec83087_4450_1_1164

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1185 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_735) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_735 (ec83087_4450_1_516 p L m ν) (ec83087_4450_1_1182 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1186 :
    Nat :=
  Nat.add ec83087_4450_1_1135 ec83087_4450_1_1167

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1187 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_741 (ec83087_4450_1_616 p) (ec83087_4450_1_1185 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1188 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_747) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_747 (ec83087_4450_1_549 p) (ec83087_4450_1_1187 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1189 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1206 :
    Nat :=
  Nat.add ec83087_4450_1_1171 ec83087_4450_1_1177

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1207 :
    Nat :=
  Nat.add ec83087_4450_1_1184 ec83087_4450_1_1183

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1210 :
    Nat :=
  Nat.add ec83087_4450_1_1186 ec83087_4450_1_1206

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_1773 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_507 p L m ν

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

/-! ### Factorization of numerical values -/

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

namespace Boundary

variable {φ : Stubs k → Stubs k} {l : ℕ}

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)

instance instFintypeOfFinite [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

end Boundary

open Classical

end Window

/-! ### Terminal and cost statistics on assemblies -/

/-! ### Counting soups and tuples of soups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_HostVerify
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
    (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet s)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queue_depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s))
    (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat
    (nat_lit 40)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact (@Nat.lt_of_le_of_lt (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.len_le (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec s) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_state s (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))) (@Nat.lt_of_lt_of_le (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

/-! ## Global cable compatibility -/

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

/-! ## Public summary coordinates -/

variable (s : Scale)

/-! ## Encoding budget and profile entropy -/

variable {s}

namespace Starter

variable (A : Starter s)

set_option maxRecDepth 4000000 in
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

/-- Serialize the key again for each packet, padding with zeros. -/
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-! ## Slab inputs -/

variable (n : Index s)

def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)

/-! ## Canonical formatting -/

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

/-! ## Grid compilation -/

end Starter

/-! ## The compressed stage -/

structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.costGate

def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)

def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

/-! ## Exposing the grammar executions inward of bundle value -/

abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)

def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

def Anchor (t : E.Tile) := E.position t = some (first s)

/-- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

def address (t : E.Tile) := addressEmb _ (E.slot t)

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

/-! ## Checking the knitting, on padded colors -/

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

/-! ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

/-! ### Validity of an aggregate -/

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}

namespace Parent

variable {M : ℕ}

variable {G : Map V} {root : V → Bool} {p : V → Label M}

variable {s wt : V → ℕ}

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v

/-! ## Names by intervals -/

variable {n : V → ℕ}

/-! ## Packaging the local certificates -/

variable {t u : ℕ}

/-- Local certificate for sums. -/
def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v

/-- Number-and-connect certificate. -/
def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

abbrev sums (M : ℕ) := Parent.sumScheme M 4
abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat

def merge (r : Label M) : Fin M := r.1.1

def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)

variable {G p}

def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)

variable {n : V → Fin M}

theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)

theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorConstruction
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)

variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V]

def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)

variable (G : Map V) (n : V → Fin M)

theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by

    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK

def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)

abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

namespace Profile

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p

lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)

lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))

lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp

lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)

  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le

/-! ### Direct sum -/

omit [Nonempty X] [Finite Y] [Nonempty Y] in
/-- If several disjoint summands yield a common resource, the direct sum
yields it tensored with a selector: at each site use block membership to
multiplex restrictions. -/
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0

  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine ite_eq_right ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [ite_eq_left (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]

lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))

lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)

end Profile

/-! ### Dropping labels -/

section

variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

namespace Push

variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩

lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split

    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp

end Push
end

namespace Profile

variable (v : Profile) {s t : Finset Plane}

lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (ite_eq_left
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]

lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)

/-! ### TP upper bound -/

/-- Paying at most the cost of wires. -/
def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b

lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))

variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}

lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le

lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]

  refine Finset.prod_le_prod (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))

lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring

/-! ### FlatTest : exactly the tight profiles -/

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Spec
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- Products of wire and triple labels, with positions allowed to coincide.
`IsTarget L Y w` records the layout, tensor and nominal price (bits × length).
Includes the empty product. Use `reindex` to rearrange legs. -/
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w

/-- No discounted approximations with small ℓ¹ error and expensive
but highly divisible residual.

The archimedean tolerance shrinks exponentially in the tensor power `n`.
`Z` pays a denominator cost of `u` bits per copy but is cheaper by `g` per
copy. `D` allows overhead `h` per copy, but with divisibility by `v` bits per
copy. The hypothesis says even after paying that overhead on just enough
copies to offset the denominators, the total price would still have a
strict discount. -/
class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹

end OAI.NumberTheory.Transcendence.Tensor
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Upgrade
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upgrade to wires

An asymptotically lossless relaying procedure on powers of tensors.
We show that the price of labels in a tight profile is given exactly
by mean width. Crucially, the relay uses integral coefficients with
controlled magnitude, so we can later transport mesh obstructions
with acceptable tolerances.

The atomic step is a cap (see Geometry and Mask): add a site to
a label and simultaneously extract a wire, paying the change in
prescribed cost via TP.

To upgrade, add two sufficiently far opposite points then drop the
original label sites, leaving only wires. This suffices by geometry
of width in the plane.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Reso

variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]

namespace Gives

lemma refl (A : Reso) : A.Gives A 0 0 := push ⟨id, A.L.local_id, fun _ => rfl⟩

lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)

lemma carry (h : A.Gives B p b) (C : Reso) : (A.mul C).Gives (B.mul C) p b := by
  simpa using h.mul (refl C)

lemma pi {f g : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Gives (g i) (P i) (S i)) :
    (Reso.pi f).Gives (Reso.pi g) (∑ i, P i) (∑ i, S i) := by
  let r i := (h i).some
  have he : ((Reso.pi f).L.prod (Reso.pi g).L).Local
      (Layout.pi (fun i => (f i).L.prod (g i).L)) (fun x i => (x.1 i, x.2 i)) :=
    fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
  unfold Reso.pi at *
  refine ⟨⟨_, ?_, (TP.tpi (fun i => (r i).budget)).pull he, fun x => ?_, fun z => ?_⟩⟩
  · exact fun _ => prod_mem fun i _ => (r i).int _
  · simp only [tpi_apply, norm_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i, y)‖)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => (r i).amp _
  · simp only [tpi_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (f i).T x * (r i).k (x, z i))]
    exact Finset.prod_congr rfl fun i _ => (r i).send _

lemma pow0 (h : A.Gives B 0 0) (n : ℕ) : (A.pow n).Gives (B.pow n) 0 0 := by
  simpa using pi (fun _ : Fin n => h)

lemma fold_mul (A B : Reso) (n : ℕ) :
    ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0 := by
  refine (equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩) ?_).2
  exact fun x => Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2)

end Gives

/-! ### Reduction to wires -/

/-- A fixed choice for the upgraded target: a robust target
priced exactly by any tight profile. -/
def Done (A : Reso) (p : ℝ) : Prop :=
  IsTarget A.L A.T p ∧ ∀ v : Profile, v.Tight → A.price v = 2 ^ p

/-- Upgradable to wires with the specified amplification budget. -/
def Ready (A : Reso) (p b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B q, Done B q ∧
    ∀ᶠ n : ℕ in atTop, (A.pow n).Gives (B.pow n) ((q - p + ε) * n) (b * n)

lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  v.mul A.L B.L A.T B.T

lemma price_pow (A : Reso) (v : Profile) (n : ℕ) : (A.pow n).price v = A.price v ^ n :=
  v.pow A.L A.T n

lemma Done.mul (h : A.Done p) (g : B.Done q) : (A.mul B).Done (p + q) :=
  ⟨h.1.prod g.1, fun v hv => by rw [price_mul, h.2 v hv, g.2 v hv,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]⟩

namespace Ready

lemma mono (h : A.Ready p b) (hp : q ≤ p) (hb : b ≤ c) : A.Ready q c := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h ε he
  exact ⟨B, r, hr, g.mono (fun _ hn => hn.mono (by gcongr) (by gcongr))⟩

lemma closed (h : ∀ ε : ℝ, 0 < ε → A.Ready (p-ε) b) : A.Ready p b := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h _ (half_pos he) _ (half_pos he)
  rw [show r - (p - ε/2) + ε/2 = r-p+ε by ring] at g
  exact ⟨B, r, hr, g⟩

lemma of_done (h : A.Gives B 0 0) (g : B.Done p) : A.Ready p 0 :=
  fun _ he => ⟨B, p, g, .of_forall fun n => (h.pow0 n).mono (by rw [sub_self]; positivity)
    (by simp)⟩

lemma step {r : ℝ} (hc : C.Done r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p + r+ε) * n) (b * n))
    (g : B.Ready q c) : A.Ready p (b + c) := by
  intro ε he
  obtain ⟨D, d, hd, gd⟩ := g _ (half_pos he)
  refine ⟨_, _, hd.mul hc, ?_⟩
  filter_upwards [h _ (half_pos he), gd] with n s f
  exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

end Ready

lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht

lemma price_pow_eq {v : Profile} (hp : A.price v = 2 ^ p) (n : ℕ) :
    (A.pow n).price v = 2 ^ (p * n) := by
  rw [price_pow, hp, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]

lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]

end Reso

open Reso
namespace Cap

lemma edge_done (a b : Plane) (I : Type) [Fintype I] [Nonempty I] :
    (edge a b I).Done (dist a b * bits I) :=
  ⟨.wire .., fun v hv => by rw [← hv]; exact v.wire_eq ..⟩

variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]

variable {I}


variable (I)

variable {k : ℕ}

lemma Chain.ready (h : Chain s t k) {δ r : ℝ}
    (g : (label t I).Ready (width t * bits I - δ) r) :
    (label s I).Ready (width s * bits I - δ) (3 * bits I * k + r) := by
  induction h with
  | refl =>
    have := bits_nonneg I
    exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
  | @cons s t u a b c n step _ ih =>
    rw [Nat.cast_add, Nat.cast_one, show 3 * bits I * (n + 1) + r =
      3 * bits I + (3 * bits I * n + r) by ring]
    refine Ready.step (edge_done a b I) ?_ (ih g)
    intro ε he
    rw [show (width t * bits I - δ) - (width s * bits I - δ) + dist a b * bits I =
      perim3 a b c * bits I by linear_combination bits I * step.exact_gain]
    exact step.relay I he

lemma ready (hs : s.Nonempty) :
    (label s I).Ready (width s * bits I) (10 * bits (s → I)) := by
  refine Ready.closed (fun δ hd => ?_)
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c2 : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    simp [t]
    exact fun x hx => (hz x hx).le

  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have last : (label u I).Ready (width u * bits I - δ) 0 :=
    (Ready.of_done drop (edge_done ..)).mono (by
      change width u ≤ _ at hw
      linarith only [he, hm, mul_le_mul_of_nonneg_right hw hb]) le_rfl
  refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
  have ht : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast Finset.card_insert_le ..
  have hs1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp [bits_fun]
  linarith only [mul_le_mul_of_nonneg_right ht hb, mul_le_mul_of_nonneg_right hs1 hb, hb]

/-! ### Tight prices -/

variable {v : Profile}

lemma bool_price (v : Profile) (s : Finset Plane) :
    (label s Bool).price v = 2 ^ v.overhead s :=
  (v.rpow_log _ (Profile.shared_ne _ _)).symm

lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]

  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]

lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)

end Cap

theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- Amplification with the minimal confusability relation. -/
def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

namespace CanRoute

/-- Local reindexing. On the input side we can have an embedding as long
as it's onto the ideal support. -/
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))

end CanRoute

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Table
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-error bookkeeping: tables with split budgets

A table giving an exact tensor expansion carries two filtrations,
on rows and columns respectively:

* The row sums can have a small archimedean norm (we do **not**
  need this entry-by-entry in the row).
* Every entry can have a divisibility guarantee.

In powers we first discard rows of large archimedean exponent (small
in the whole row), then entries of large divisibility exponent. To
make this useful we want all the remaining entries cheap, which is
most cleanly maintained using a price bound affine in the two exponents.

`Table.discount` turns such estimates for a single block into a
`BlockDiscount`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

/-! ## Divisibility with signed exponents -/

/-! ## Table powers -/

namespace Table

variable {I J X : Type}

def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_AmplifyPrice
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying the price saving

Here we use the geometric amplifier as a black box. We deduce that,
if the block obstruction is valid, the discounted modular
approximations are impossible.

The price bound we track is affine-linear in the two error exponents of
the table. The coefficients are scaled down in the packing, so we can
allow arbitrarily large precision in the final block problem by choosing
a sufficiently large amplification ratio. Meanwhile, the number of terms
in the table-expansion for a block is controlled by taking a sufficiently
large initial tensor power (where we feed in the hypothesis).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}

namespace Table

/-! ## Surviving the push

A table survives if its row estimates are strong enough to give
row estimates after pushing through a route. We allow transforming
the table depending on the route and a modest loss on the estimates
(to be absorbed by the amplification ratio).

There will be two versions:

* ℓ¹-error with the minimal confusability relation (below)
* Frobenius error with support cosets and random transformations
  (later file)

All price and two-error bookkeeping is common.
-/

variable [Fintype I] [Fintype J]

/-- An exact expansion of the zero-one target satisfying
divisibility and the affine price bound. -/
structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β

/-- We can satisfy the row estimates after pushing, with
a loss of (#rows times output dimension). -/
def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))

/-- Survival also in products. -/
def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))

end Table

open Filter

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/-- Pulling an amplifier back. -/
def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩

namespace Label
variable (t : Label)

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

end Label

namespace Book
variable (b : Book)

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

/-- Representable at cost `w`. -/
def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

/-- Can extract copies of `W` from an array at placements `f`. -/
def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

/-- What we need of a single grid. -/
def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Final
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v

def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z

def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)

variable (o : Plane)

def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)

def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))

def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖

/-! ## Pricing the protocol -/

def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

variable (f : Side → Plane)

def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)

def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A

/-! ## The wire length estimate -/

def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖

def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)

/-! ## Finishing -/

open Filter

end Robust.Label

open Robust

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

variable {r s t : Raw S}

/-! ### Commutative monoid -/

namespace Raw

/-! ### Mapping sites -/

lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm

end Raw

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

/-! ### Bounds -/

/-! ### Allowed objects -/

/-! ### Wires -/

open Classical

/-! ### One bounded restriction -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instMul _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instOne _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instSupDistrib
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

/-! ### Rounding pure tensors -/

/-! ### Simulations -/

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

/-! ### Comparisons of menus -/

open scoped Pointwise

namespace Play

lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩

end Play

open Filter

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Trajectory
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise
open Filter

variable {S S' S'' : Type} {m : Mode}

namespace Traj

lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]

end Traj

variable {x y z : Traj S m}

/-! ### Individual objects and units -/

variable {a b : Obj S}

variable {f : S → S'} {u w : Traj S' m}

lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩

lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩

/-! ### Baskets -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_LogPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry interface: deriving the laws from prices -/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

variable {v : Traj S m → ℝ}

lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))

variable [Fintype S] [Nonempty S]

lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)

lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]

/-! ### Ordinary sums -/

section Strict

variable {w : Traj S .strict → ℝ}

lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]

  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i

lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc

def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _

end Strict

/-! ### The family for metric geometry -/

lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)

lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩

section Geometry
variable [PriceGeometry]

lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]

def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws

def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩

variable [MetricResults]

lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩

end Geometry

/-! ### Upper bounds from the synthetic predicate -/

lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]

variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}

/-- One wire network, possibly using sites outside the terminals.
Extend the price to all sites used, keeping the Lipschitz bound. -/
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]

theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp <;> ring)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Block
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The block obstruction

We suppose that in modular mode, prices realizing the plane are available.
Then fixed-alphabet block discounts at every precision and entropy would
give a modular transaction comparing a product of wires to a strictly
cheaper basket of wires. This contradiction establishes `BlockObstruction`.

For each requested rate, we pass through the discount's alphabet
as an intermediate supply. It is obtained by a *strict* transaction
from the cheaper basket, using our pricing of the synthetic predicate
and tropical comparison. Thus the complex tensors in the alphabet
don't have to be resources in modular mode.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter
variable {S : Type}

/-- A wire basket, at Euclidean budget P. -/
def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP

open Classical

section Budget

variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]

variable [Nonempty S] [PriceGeometry]

variable [MetricResults]

include hp in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g

end Budget

/-! ### Block simulations -/

namespace Discount

structure Model (S : Type) (W : Wires Plane) where
  p : S → Plane
  inj : Function.Injective p
  f : Plane → S
  eq : ∀ x ∈ endpoints W, p (f x) = x

variable {W : Wires Plane} (M : Model S W)

abbrev target := (Raw.wires W).map M.f

lemma layout_target : (target M).lay.map M.p = W.layout := by
  change ((W.layout).map M.f).map M.p = _
  rw [← Layout.map_comp]
  simp [Wires.layout, Layout.wire, M.eq _ (src_mem W _), M.eq _ (dst_mem W _)]

variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)

abbrev block := Raw.pi (fun _ : D.H => target M)

abbrev letter (i : {i // D.z i ≠ 0}) :=
  Raw.of (block M D).lay (D.z i) i.property

lemma letter_tp (i) :
    TP ((letter M D i).lay.map M.p) (letter M D i).val (D.price i) := by
  change TP ((Layout.pi fun _ => (target M).lay).map M.p) (D.z i) _
  rw [Layout.map_pi, layout_target]
  exact D.tp i

variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]

include M in
lemma price_nonneg (i : D.I) (hi : D.z i ≠ 0) : 0 ≤ D.price i :=
  nonneg_of_tp M.inj (letter_tp M D ⟨i, hi⟩)

variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)

def alphabet : Basket S .strict {i // D.z i ≠ 0} where
  letter i := (letter M D i).obj
  allowed _ := Obj.allowed_strict _
  weight i := (D.price i + (Fintype.card D.H)* (δ/4)) / (W.cost-δ/2)
  pos i := div_pos (add_pos_of_nonneg_of_pos (price_nonneg M D i i.property)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity))) hP

end Discount

open Discount

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

variable {X Y R R' : Type}

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type} (P : LogPrice S)

def Charge [Finite X] (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  T ≠ 0 → P.val L T ≤ p

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

end Cut

/-! ## Splitting a moving leg

We now aim at joint convexity. Given a tensor with two movable legs,
we use the unbalanced decomposition to split the first one, relative
to a chosen pair of sites a,b. Specifically, we view that leg as
attached to an output leg by an identity wire, take a power, add a large
auxiliary wire between a and b, and apply the decomposition to this
pair of wires.

A summand has high price (for any chosen target placement). Each
summand has upper bounds when placing the output along [a,b]. After
accounting for auxiliary wire cost:

* It costs no more than the parent at the same position, since the
  replacement can be done right there.
* The plus summand costs at most the parent's cost with first leg at
  b, plus cut size excess (over the auxiliary wire size) times distance
  from b. Indeed the cut separates output (and auxiliary a) from input
  (and auxiliary b). The other summand satisfies the bound with a,b
  reversed.

Thus we get a new landscape of two-leg placement costs with **one**
of two shifted bounds. We allow affine rescaling throughout.
-/

variable {Z I : Type}

/-- f is an affine rescaling of a two-leg cost. -/
def Landscape (f : S → S → ℝ) : Prop :=
  ∃ (X Z I : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype I)
    (L : Layout S I) (T : X × Z × I → ℂ) (k b : ℝ),
    T ≠ 0 ∧ 0 < k ∧ ∀ x y, P.val (placed X Z L x y) T = k * f x y + b

variable {P} {f : S → S → ℝ}

variable (P)

/-- Bounds for the new cost g, comparing back to f.
c is the shift, including error. -/
def PullTo (a b : S) (f g : S → S → ℝ) (c : ℝ) : Prop :=
  ∀ {x : S} {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 → Between P.d a b x t → ∀ y,
    g x y ≤ f x y ∧ g x y ≤ f b y + (1-t)*c

/-- Goal of splitting, with chosen target placement x,y. -/
def SplitGoal (f : S → S → ℝ) (a b x y : S) (c ε : ℝ) : Prop :=
  ∃ g, P.Landscape g ∧ f x y ≤ g x y + ε ∧
    (P.PullTo a b f g (c+ε) ∨ P.PullTo b a f g (-c+ε))

/-! ## Coupling two moves

First split to interpolate one leg by balancing both outcomes at the
usual interpolated value. Then we start with the bound obtained by
independent moves and bootstrap it to synchronized moves. This avoids
compactness/exposure arguments about low-discrepancy tensors. In fact
any universal coupling bound bootstraps to one with both off-diagonal
masses halved: apply the bound to the landscape from another split. One
of the off-diagonal outcomes can be charged to a diagonal one (plus the
shift), and we can set the shift to equalize.
-/

open Set

end LogPrice

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end


