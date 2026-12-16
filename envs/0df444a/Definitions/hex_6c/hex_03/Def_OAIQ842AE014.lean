-- Prove2me | Definitions.hex_6c.hex_03.Def_OAIQ842AE014
-- name    : OAIQ842AE014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:29:11.314754+00:00
-- url     : https://prove2.me/theorems/6c03fe06-c233-5881-85f6-890e44b6aa6d
-- title:
--   Definitions bundle OAIQ842AE014 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 553 declarations of OpenAI's Lean: 552 definitions and 1 theorem. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6787_1_57`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6787_1g1_54`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6894_1_44`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6894_1g1_63`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6894_1g1_71`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_310`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_319`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_333`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_337`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_341`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_342`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_345`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_421`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_304`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_324`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_333`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_340`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_341`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_342`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_345`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_423`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_106`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_113`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_119`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_122`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_99`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2245`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2246`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2247`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2250`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2251`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2253`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2254`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2255`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2256`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2257`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2258`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2259`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2260`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_2261` and 512 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_NetworkConstruction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean), [`ABC_Effective_Price_Budget`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Budget.lean), [`ExtendedRiemannHypothesis_Price_HeightProfile`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/HeightProfile.lean), [`Transcendence_Tensor_Diagonal_HostVerify`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostVerify.lean).
--
--   **Imports.** It imports the bundles `OAIQ842AE008`, `OAIQ842AE009`, `OAIQ842AE010` and `OAIQ842AE011` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE016`; the statements `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4866`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4866_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4870`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4870_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4892`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4892_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4911`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4911_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4922`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4922_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4929`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4929_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4932` and `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4932_q842`; the proofs of `OAI_NumberTheory_ABC_Cost_prices`, `OAI.NumberTheory.ABC.Cost.prices_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_558`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_558_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4102`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4102_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4866`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4866_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4870`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4870_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4892`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4892_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4911`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4911_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4922`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4922_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4929`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4929_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4932`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4932_q842`, `OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4938`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4938_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_q842`.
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.WithTop
import Definitions.hex_c5.hex_6e.Def_OAIQ842AE008
import Definitions.hex_19.hex_d4.Def_OAIQ842AE009
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Definitions.hex_dc.hex_de.Def_OAIQ842AE011

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

@[reducible] noncomputable def ec41470_6787_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec41470_6787_1g1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec41470_6894_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec41470_6894_1g1_63 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_6894_1g1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_6894_1g1_63

@[reducible] noncomputable def ec41470_7091_1_310 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_7091_1_319 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1_310

@[reducible] noncomputable def ec41470_7091_1_333 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec41470_7091_1_319

@[reducible] noncomputable def ec41470_7091_1_337 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7091_1_319

@[reducible] noncomputable def ec41470_7091_1_341 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec41470_7091_1_319

@[reducible] noncomputable def ec41470_7091_1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_7091_1_319

@[reducible] noncomputable def ec41470_7091_1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7091_1_319

@[reducible] noncomputable def ec41470_7091_1_421 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7091_1_137 ec41470_7091_1_341

@[reducible] noncomputable def ec41470_7091_1g1_304 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_7091_1g1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1g1_304

@[reducible] noncomputable def ec41470_7091_1g1_333 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_7091_1g1_324

@[reducible] noncomputable def ec41470_7091_1g1_340 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7091_1g1_324

@[reducible] noncomputable def ec41470_7091_1g1_341 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec41470_7091_1g1_324

@[reducible] noncomputable def ec41470_7091_1g1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7091_1g1_324

@[reducible] noncomputable def ec41470_7091_1g1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec41470_7091_1g1_324

@[reducible] noncomputable def ec41470_7091_1g1_423 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7091_1g1_135 ec41470_7091_1g1_345

@[reducible] noncomputable def ec41470_7169_1_99 :
    Real :=
  @OfNat.ofNat Real (nat_lit 64) (@instOfNatAtLeastTwo Real (nat_lit 64) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 63) (instOfNatNat (nat_lit 63))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 62) (instOfNatNat (nat_lit 62))))))

@[reducible] noncomputable def ec41470_7169_1_106 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_7169_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7169_1_106

@[reducible] noncomputable def ec41470_7169_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_7169_1_113

@[reducible] noncomputable def ec41470_7169_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7169_1_113

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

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

@[reducible] noncomputable def ec59007_951_1_232 :
    Nat :=
  ec59007_951_1_203 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_233 :
    Nat :=
  ec59007_951_1_193 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_234 :
    Nat :=
  ec59007_951_1_182 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_249 :
    Nat :=
  ec59007_951_1_171 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_250 :
    Nat :=
  ec59007_951_1_207 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_251 :
    Nat :=
  ec59007_951_1_206 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_259 :
    Nat :=
  ec59007_951_1_202 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_267 :
    Nat :=
  ec59007_951_1_209 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_271 :
    Nat :=
  ec59007_951_1_187 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_272 :
    Nat :=
  ec59007_951_1_189 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_276 :
    Nat :=
  ec59007_951_1_172 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_277 :
    Nat :=
  ec59007_951_1_179 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_367 :
    Nat :=
  ec59007_951_1_189 ec59007_951_1_85

@[reducible] noncomputable def ec59007_951_1_371 :
    Nat :=
  ec59007_951_1_190 ec59007_951_1_28

@[reducible] noncomputable def ec59007_951_1_376 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec59007_951_1_217

@[reducible] noncomputable def ec59007_951_1_379 :
    Nat :=
  ec59007_951_1_347 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_380 :
    Nat :=
  ec59007_951_1_303 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_382 :
    Nat :=
  ec59007_951_1_300 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_383 :
    Nat :=
  ec59007_951_1_297 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_388 :
    Nat :=
  ec59007_951_1_343 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_390 :
    Nat :=
  Nat.mul (nat_lit 718) ec59007_951_1_277

@[reducible] noncomputable def ec59007_951_1_391 :
    Nat :=
  ec59007_951_1_306 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_392 :
    Nat :=
  Nat.mul (nat_lit 1832) ec59007_951_1_249

@[reducible] noncomputable def ec59007_951_1_393 :
    Nat :=
  ec59007_951_1_185 ec59007_951_1_22

@[reducible] noncomputable def ec59007_951_1_394 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_214

@[reducible] noncomputable def ec59007_951_1_395 :
    Nat :=
  Nat.mul (nat_lit 1001) ec59007_951_1_233

@[reducible] noncomputable def ec59007_951_1_405 :
    Nat :=
  ec59007_951_1_289 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_408 :
    Nat :=
  ec59007_951_1_182 ec59007_951_1_45

@[reducible] noncomputable def ec59007_951_1_410 :
    Nat :=
  ec59007_951_1_202 ec59007_951_1_44

@[reducible] noncomputable def ec59007_951_1_415 :
    Nat :=
  Nat.mul (nat_lit 70) ec59007_951_1_232

@[reducible] noncomputable def ec59007_951_1_416 :
    Nat :=
  ec59007_951_1_187 ec59007_951_1_55

@[reducible] noncomputable def ec59007_951_1_417 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_250

@[reducible] noncomputable def ec59007_951_1_423 :
    Nat :=
  ec59007_951_1_207 ec59007_951_1_61

@[reducible] noncomputable def ec59007_951_1_427 :
    Nat :=
  ec59007_951_1_208 ec59007_951_1_28

@[reducible] noncomputable def ec59007_951_1_428 :
    Nat :=
  ec59007_951_1_339 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_429 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_219

@[reducible] noncomputable def ec59007_951_1_433 :
    Nat :=
  ec59007_951_1_170 ec59007_951_1_30

@[reducible] noncomputable def ec59007_951_1_437 :
    Nat :=
  ec59007_951_1_203 ec59007_951_1_85

@[reducible] noncomputable def ec59007_951_1_438 :
    Nat :=
  ec59007_951_1_334 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_439 :
    Nat :=
  ec59007_951_1_313 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_443 :
    Nat :=
  ec59007_951_1_206 ec59007_951_1_68

@[reducible] noncomputable def ec59007_951_1_446 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_259

@[reducible] noncomputable def ec59007_951_1_447 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_234

@[reducible] noncomputable def ec59007_951_1_452 :
    Nat :=
  Nat.mul (nat_lit 594) ec59007_951_1_267

@[reducible] noncomputable def ec59007_951_1_453 :
    Nat :=
  ec59007_951_1_172 ec59007_951_1_42

@[reducible] noncomputable def ec59007_951_1_454 :
    Nat :=
  ec59007_951_1_345 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_456 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_276

@[reducible] noncomputable def ec59007_951_1_459 :
    Nat :=
  ec59007_951_1_177 ec59007_951_1_68

@[reducible] noncomputable def ec59007_951_1_460 :
    Nat :=
  ec59007_951_1_180 ec59007_951_1_19

@[reducible] noncomputable def ec59007_951_1_465 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_271

@[reducible] noncomputable def ec59007_951_1_498 :
    Nat :=
  ec59007_951_1_301 ec59007_951_1_27

@[reducible] noncomputable def ec59007_951_1_499 :
    Nat :=
  Nat.mul (nat_lit 200) ec59007_951_1_371

@[reducible] noncomputable def ec59007_951_1_500 :
    Nat :=
  Nat.mul (nat_lit 69) ec59007_951_1_438

@[reducible] noncomputable def ec59007_951_1_504 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_367

@[reducible] noncomputable def ec59007_951_1_505 :
    Nat :=
  ec59007_951_1_475 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_508 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_443

@[reducible] noncomputable def ec59007_951_1_514 :
    Nat :=
  Nat.mul (nat_lit 16) ec59007_951_1_464

@[reducible] noncomputable def ec59007_951_1_520 :
    Nat :=
  ec59007_951_1_335 ec59007_951_1_67

@[reducible] noncomputable def ec59007_951_1_544 :
    Nat :=
  ec59007_951_1_468 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_562 :
    Nat :=
  ec59007_951_1_471 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_569 :
    Nat :=
  Nat.mul (nat_lit 10) ec59007_951_1_459

@[reducible] noncomputable def ec59007_951_1_571 :
    Nat :=
  ec59007_951_1_480 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_573 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_173 ec59007_951_1_94

@[reducible] noncomputable def ec59007_951_1_575 :
    Nat :=
  ec59007_951_1_487 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_586 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_423

@[reducible] noncomputable def ec59007_951_1_589 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_408

@[reducible] noncomputable def ec59007_951_1_593 :
    Nat :=
  ec59007_951_1_484 (nat_lit 1)

@[reducible] noncomputable def ec59007_951_1_595 :
    Nat :=
  ec59007_951_1_297 ec59007_951_1_29

@[reducible] noncomputable def ec59007_951_1_598 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_197 ec59007_951_1_95

@[reducible] noncomputable def ec59007_951_1_604 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_427

@[reducible] noncomputable def ec59007_951_1_606 :
    Nat :=
  Nat.mul (nat_lit 5865) ec59007_951_1_405

@[reducible] noncomputable def ec59007_951_1_614 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_410

@[reducible] noncomputable def ec59007_951_1_619 :
    Nat :=
  ec59007_951_1_329 ec59007_951_1_20

@[reducible] noncomputable def ec59007_951_1_624 :
    Nat :=
  ec59007_951_1_338 ec59007_951_1_37

@[reducible] noncomputable def ec59007_951_1_626 :
    Nat :=
  ec59007_951_1_348 ec59007_951_1_9

@[reducible] noncomputable def ec59007_951_1_629 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_453

@[reducible] noncomputable def ec59007_951_1_632 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1831)) ec59007_951_1_446

@[reducible] noncomputable def ec59007_951_1_637 :
    Nat :=
  ec59007_951_1_2 ec59007_951_1_447

@[reducible] noncomputable def ec59007_951_1_638 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 717)) ec59007_951_1_456

@[reducible] noncomputable def ec59007_951_1_641 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec59007_951_1_417

@[reducible] noncomputable def ec59007_951_1_646 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec59007_951_1_429

@[reducible] noncomputable def ec59007_951_1_648 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1000)) ec59007_951_1_465

@[reducible] noncomputable def ec59007_951_1_659 :
    Nat :=
  ec59007_951_1_316 ec59007_951_1_109

@[reducible] noncomputable def ec59007_951_1_661 :
    Nat :=
  Nat.mul (nat_lit 146625) ec59007_951_1_571

@[reducible] noncomputable def ec59007_951_1_664 :
    Nat :=
  ec59007_951_1_293 ec59007_951_1_151

@[reducible] noncomputable def ec59007_951_1_680 :
    Nat :=
  ec59007_951_1_469 ec59007_951_1_83

@[reducible] noncomputable def ec59007_951_1_681 :
    Nat :=
  ec59007_951_1_472 ec59007_951_1_66

@[reducible] noncomputable def ec59007_951_1_697 :
    Nat :=
  Nat.mul (nat_lit 322575) ec59007_951_1_575

@[reducible] noncomputable def ec59007_951_1_702 :
    Nat :=
  Nat.mul (nat_lit 100) ec59007_951_1_595

@[reducible] noncomputable def ec59007_951_1_706 :
    Nat :=
  Nat.mul (nat_lit 299239424) ec59007_951_1_562

@[reducible] noncomputable def ec59007_951_1_709 :
    Nat :=
  ec59007_951_1_476 ec59007_951_1_21

@[reducible] noncomputable def ec59007_951_1_722 :
    Nat :=
  ec59007_951_1_334 ec59007_951_1_118

@[reducible] noncomputable def ec59007_951_1_734 :
    Nat :=
  ec59007_951_1_323 ec59007_951_1_107

@[reducible] noncomputable def ec59007_951_1_741 :
    Nat :=
  ec59007_951_1_479 ec59007_951_1_16

@[reducible] noncomputable def ec59007_951_1_751 :
    Nat :=
  ec59007_951_1_48 ec59007_951_1_508

@[reducible] noncomputable def ec59007_951_1_755 :
    Nat :=
  ec59007_951_1_41 ec59007_951_1_604

@[reducible] noncomputable def ec59007_951_1_771 :
    Nat :=
  ec59007_951_1_467 ec59007_951_1_147

@[reducible] noncomputable def ec59007_951_1_779 :
    Nat :=
  ec59007_951_1_483 ec59007_951_1_136

@[reducible] noncomputable def ec59007_951_1_785 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_734

@[reducible] noncomputable def ec59007_951_1_791 :
    Nat :=
  ec59007_951_1_469 ec59007_951_1_140

@[reducible] noncomputable def ec59007_951_1_798 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_723

@[reducible] noncomputable def ec59007_951_1_810 :
    Nat :=
  Nat.mul (nat_lit 256) ec59007_951_1_699

@[reducible] noncomputable def ec59007_951_1_827 :
    Nat :=
  ec59007_951_1_468 ec59007_951_1_266

@[reducible] noncomputable def ec59007_951_1_832 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_791

@[reducible] noncomputable def ec59007_951_1_841 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_767

@[reducible] noncomputable def ec59007_951_1_844 :
    Nat :=
  Nat.mul (nat_lit 64) ec59007_951_1_779

@[reducible] noncomputable def ec59007_951_1_855 :
    Nat :=
  ec59007_951_1_48 ec59007_951_1_785

@[reducible] noncomputable def ec59007_951_1_857 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_798

@[reducible] noncomputable def ec59007_951_1_861 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_827

@[reducible] noncomputable def ec59007_951_1_862 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_829

@[reducible] noncomputable def ec59007_951_1_865 :
    Nat :=
  Nat.add ec59007_951_1_395 ec59007_951_1_416

@[reducible] noncomputable def ec59007_951_1_868 :
    Nat :=
  Nat.add ec59007_951_1_569 ec59007_951_1_251

@[reducible] noncomputable def ec59007_951_1_876 :
    Nat :=
  Nat.add ec59007_951_1_376 ec59007_951_1_393

@[reducible] noncomputable def ec59007_951_1_877 :
    Nat :=
  Nat.add ec59007_951_1_499 ec59007_951_1_222

@[reducible] noncomputable def ec59007_951_1_878 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_834

@[reducible] noncomputable def ec59007_951_1_881 :
    Nat :=
  Nat.add (nat_lit 0) ec59007_951_1_835

@[reducible] noncomputable def ec59007_951_1_893 :
    Nat :=
  ec59007_951_1_40 ec59007_951_1_841

@[reducible] noncomputable def ec59007_951_1_901 :
    Nat :=
  Nat.add ec59007_951_1_390 ec59007_951_1_629

@[reducible] noncomputable def ec59007_951_1_909 :
    Nat :=
  Nat.add ec59007_951_1_392 ec59007_951_1_614

@[reducible] noncomputable def ec59007_951_1_914 :
    Nat :=
  Nat.add ec59007_951_1_394 ec59007_951_1_586

@[reducible] noncomputable def ec59007_951_1_916 :
    Nat :=
  Nat.add ec59007_951_1_452 ec59007_951_1_589

@[reducible] noncomputable def ec59007_951_1_923 :
    Nat :=
  ec59007_951_1_40 ec59007_951_1_862

@[reducible] noncomputable def ec59007_951_1_928 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_881

@[reducible] noncomputable def ec59007_951_1_952 :
    Nat :=
  Nat.add ec59007_951_1_520 ec59007_951_1_514

@[reducible] noncomputable def ec59007_951_1_998 :
    Nat :=
  Nat.add ec59007_951_1_500 ec59007_951_1_702

@[reducible] noncomputable def ec59007_951_1_2245 :
    Nat :=
  Nat.add ec59007_951_1_1665 ec59007_951_1_1782

@[reducible] noncomputable def ec59007_951_1_2246 :
    Nat :=
  Nat.add ec59007_951_1_1696 ec59007_951_1_1737

@[reducible] noncomputable def ec59007_951_1_2247 :
    Nat :=
  Nat.add ec59007_951_1_1835 ec59007_951_1_1612

@[reducible] noncomputable def ec59007_951_1_2250 :
    Nat :=
  Nat.add ec59007_951_1_1663 ec59007_951_1_1805

@[reducible] noncomputable def ec59007_951_1_2251 :
    Nat :=
  Nat.add ec59007_951_1_1482 ec59007_951_1_1908

@[reducible] noncomputable def ec59007_951_1_2253 :
    Nat :=
  Nat.add ec59007_951_1_1894 ec59007_951_1_1475

@[reducible] noncomputable def ec59007_951_1_2254 :
    Nat :=
  Nat.add ec59007_951_1_1810 ec59007_951_1_1666

@[reducible] noncomputable def ec59007_951_1_2255 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3852585664394035198)) ec59007_951_1_2240

@[reducible] noncomputable def ec59007_951_1_2256 :
    Nat :=
  ec59007_951_1_76 ec59007_951_1_2244

@[reducible] noncomputable def ec59007_951_1_2257 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_2241

@[reducible] noncomputable def ec59007_951_1_2258 :
    Nat :=
  ec59007_951_1_33 ec59007_951_1_2245

@[reducible] noncomputable def ec59007_951_1_2259 :
    Nat :=
  Nat.add ec59007_951_1_1736 ec59007_951_1_1754

@[reducible] noncomputable def ec59007_951_1_2260 :
    Nat :=
  Nat.add ec59007_951_1_1864 ec59007_951_1_1612

@[reducible] noncomputable def ec59007_951_1_2261 :
    Nat :=
  Nat.add ec59007_951_1_1867 ec59007_951_1_1580

@[reducible] noncomputable def ec59007_951_1_2262 :
    Nat :=
  ec59007_951_1_81 ec59007_951_1_2250

@[reducible] noncomputable def ec59007_951_1_2263 :
    Nat :=
  ec59007_951_1_33 ec59007_951_1_2254

@[reducible] noncomputable def ec59007_951_1_2264 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2253

@[reducible] noncomputable def ec59007_951_1_2265 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4999)) ec59007_951_1_2251

@[reducible] noncomputable def ec59007_951_1_2267 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2261

@[reducible] noncomputable def ec59007_951_1_2269 :
    Nat :=
  Nat.add ec59007_951_1_1785 ec59007_951_1_1748

@[reducible] noncomputable def ec59007_951_1_2270 :
    Nat :=
  Nat.add ec59007_951_1_1781 ec59007_951_1_1752

@[reducible] noncomputable def ec59007_951_1_2271 :
    Nat :=
  Nat.add ec59007_951_1_1656 ec59007_951_1_1857

@[reducible] noncomputable def ec59007_951_1_2272 :
    Nat :=
  Nat.add ec59007_951_1_1699 ec59007_951_1_1823

@[reducible] noncomputable def ec59007_951_1_2274 :
    Nat :=
  Nat.add ec59007_951_1_1784 ec59007_951_1_1750

@[reducible] noncomputable def ec59007_951_1_2277 :
    Nat :=
  Nat.add ec59007_951_1_1682 ec59007_951_1_1874

@[reducible] noncomputable def ec59007_951_1_2278 :
    Nat :=
  Nat.add ec59007_951_1_1764 ec59007_951_1_1805

@[reducible] noncomputable def ec59007_951_1_2280 :
    Nat :=
  ec59007_951_1_72 ec59007_951_1_2270

@[reducible] noncomputable def ec59007_951_1_2281 :
    Nat :=
  ec59007_951_1_24 ec59007_951_1_2269

@[reducible] noncomputable def ec59007_951_1_2283 :
    Nat :=
  ec59007_951_1_59 ec59007_951_1_2274

@[reducible] noncomputable def ec59007_951_1_2284 :
    Nat :=
  Nat.add ec59007_951_1_1921 ec59007_951_1_1643

@[reducible] noncomputable def ec59007_951_1_2287 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2277

@[reducible] noncomputable def ec59007_951_1_2288 :
    Nat :=
  ec59007_951_1_24 ec59007_951_1_2278

@[reducible] noncomputable def ec59007_951_1_2290 :
    Nat :=
  Nat.add ec59007_951_1_1844 ec59007_951_1_1746

@[reducible] noncomputable def ec59007_951_1_2291 :
    Nat :=
  Nat.add ec59007_951_1_1948 ec59007_951_1_1593

@[reducible] noncomputable def ec59007_951_1_2292 :
    Nat :=
  Nat.add ec59007_951_1_1915 ec59007_951_1_1662

@[reducible] noncomputable def ec59007_951_1_2297 :
    Nat :=
  Nat.add ec59007_951_1_1983 ec59007_951_1_1565

@[reducible] noncomputable def ec59007_951_1_2298 :
    Nat :=
  Nat.add ec59007_951_1_1834 ec59007_951_1_1794

@[reducible] noncomputable def ec59007_951_1_2300 :
    Nat :=
  Nat.add ec59007_951_1_1795 ec59007_951_1_1833

@[reducible] noncomputable def ec59007_951_1_2303 :
    Nat :=
  ec59007_951_1_51 ec59007_951_1_2290

@[reducible] noncomputable def ec59007_951_1_2304 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2291

@[reducible] noncomputable def ec59007_951_1_2309 :
    Nat :=
  Nat.add ec59007_951_1_1824 ec59007_951_1_1832

@[reducible] noncomputable def ec59007_951_1_2310 :
    Nat :=
  Nat.add ec59007_951_1_1753 ec59007_951_1_1881

@[reducible] noncomputable def ec59007_951_1_2311 :
    Nat :=
  Nat.add ec59007_951_1_1954 ec59007_951_1_1653

@[reducible] noncomputable def ec59007_951_1_2313 :
    Nat :=
  Nat.add ec59007_951_1_1681 ec59007_951_1_1931

@[reducible] noncomputable def ec59007_951_1_2314 :
    Nat :=
  Nat.add ec59007_951_1_1854 ec59007_951_1_1799

@[reducible] noncomputable def ec59007_951_1_2315 :
    Nat :=
  Nat.add ec59007_951_1_1773 ec59007_951_1_1863

@[reducible] noncomputable def ec59007_951_1_2316 :
    Nat :=
  Nat.add ec59007_951_1_1971 ec59007_951_1_1622

@[reducible] noncomputable def ec59007_951_1_2318 :
    Nat :=
  Nat.add ec59007_951_1_1907 ec59007_951_1_1737

@[reducible] noncomputable def ec59007_951_1_2322 :
    Nat :=
  ec59007_951_1_59 ec59007_951_1_2298

@[reducible] noncomputable def ec59007_951_1_2323 :
    Nat :=
  Nat.add ec59007_951_1_2025 ec59007_951_1_1522

@[reducible] noncomputable def ec59007_951_1_2324 :
    Nat :=
  Nat.add ec59007_951_1_1842 ec59007_951_1_1830

@[reducible] noncomputable def ec59007_951_1_2325 :
    Nat :=
  Nat.add ec59007_951_1_1827 ec59007_951_1_1850

@[reducible] noncomputable def ec59007_951_1_2326 :
    Nat :=
  ec59007_951_1_73 ec59007_951_1_2313

@[reducible] noncomputable def ec59007_951_1_2327 :
    Nat :=
  ec59007_951_1_73 ec59007_951_1_2314

@[reducible] noncomputable def ec59007_951_1_2328 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2318

@[reducible] noncomputable def ec59007_951_1_2329 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2310

@[reducible] noncomputable def ec59007_951_1_2330 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2315

@[reducible] noncomputable def ec59007_951_1_2331 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2309

@[reducible] noncomputable def ec59007_951_1_2333 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2316

@[reducible] noncomputable def ec59007_951_1_2334 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2311

@[reducible] noncomputable def ec59007_951_1_2338 :
    Nat :=
  Nat.add ec59007_951_1_1918 ec59007_951_1_1763

@[reducible] noncomputable def ec59007_951_1_2339 :
    Nat :=
  Nat.add ec59007_951_1_1993 ec59007_951_1_1639

@[reducible] noncomputable def ec59007_951_1_2340 :
    Nat :=
  Nat.add ec59007_951_1_1806 ec59007_951_1_1884

@[reducible] noncomputable def ec59007_951_1_2341 :
    Nat :=
  Nat.add ec59007_951_1_1688 ec59007_951_1_1950

@[reducible] noncomputable def ec59007_951_1_2342 :
    Nat :=
  Nat.add ec59007_951_1_1822 ec59007_951_1_1874

@[reducible] noncomputable def ec59007_951_1_2343 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_2323

@[reducible] noncomputable def ec59007_951_1_2345 :
    Nat :=
  ec59007_951_1_69 ec59007_951_1_2324

@[reducible] noncomputable def ec59007_951_1_2347 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2325

@[reducible] noncomputable def ec59007_951_1_2349 :
    Nat :=
  Nat.add ec59007_951_1_2064 ec59007_951_1_1495

@[reducible] noncomputable def ec59007_951_1_2350 :
    Nat :=
  Nat.add ec59007_951_1_1865 ec59007_951_1_1853

@[reducible] noncomputable def ec59007_951_1_2351 :
    Nat :=
  Nat.add ec59007_951_1_1299 ec59007_951_1_2114

@[reducible] noncomputable def ec59007_951_1_2352 :
    Nat :=
  Nat.add ec59007_951_1_1849 ec59007_951_1_1866

@[reducible] noncomputable def ec59007_951_1_2353 :
    Nat :=
  Nat.add ec59007_951_1_1690 ec59007_951_1_1968

@[reducible] noncomputable def ec59007_951_1_2354 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2339

@[reducible] noncomputable def ec59007_951_1_2356 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_2341

@[reducible] noncomputable def ec59007_951_1_2359 :
    Nat :=
  ec59007_951_1_69 ec59007_951_1_2342

@[reducible] noncomputable def ec59007_951_1_2362 :
    Nat :=
  Nat.add ec59007_951_1_1768 ec59007_951_1_1936

@[reducible] noncomputable def ec59007_951_1_2363 :
    Nat :=
  Nat.add ec59007_951_1_1852 ec59007_951_1_1881

@[reducible] noncomputable def ec59007_951_1_2365 :
    Nat :=
  Nat.add ec59007_951_1_1837 ec59007_951_1_1906

@[reducible] noncomputable def ec59007_951_1_2369 :
    Nat :=
  ec59007_951_1_69 ec59007_951_1_2350

@[reducible] noncomputable def ec59007_951_1_2370 :
    Nat :=
  ec59007_951_1_76 ec59007_951_1_2353

@[reducible] noncomputable def ec59007_951_1_2371 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_2351

@[reducible] noncomputable def ec59007_951_1_2372 :
    Nat :=
  ec59007_951_1_5 ec59007_951_1_2349

@[reducible] noncomputable def ec59007_951_1_2373 :
    Nat :=
  Nat.add ec59007_951_1_1701 ec59007_951_1_2002

@[reducible] noncomputable def ec59007_951_1_2375 :
    Nat :=
  Nat.add ec59007_951_1_1661 ec59007_951_1_2022

@[reducible] noncomputable def ec59007_951_1_2376 :
    Nat :=
  Nat.add ec59007_951_1_1904 ec59007_951_1_1841

@[reducible] noncomputable def ec59007_951_1_2378 :
    Nat :=
  ec59007_951_1_33 ec59007_951_1_2362

@[reducible] noncomputable def ec59007_951_1_2379 :
    Nat :=
  ec59007_951_1_69 ec59007_951_1_2363

@[reducible] noncomputable def ec59007_951_1_2380 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec59007_951_1_2365

@[reducible] noncomputable def ec59007_951_1_2381 :
    Nat :=
  Nat.add ec59007_951_1_2048 ec59007_951_1_1636

@[reducible] noncomputable def ec59007_951_1_2382 :
    Nat :=
  Nat.add ec59007_951_1_1506 ec59007_951_1_2086

@[reducible] noncomputable def ec59007_951_1_2383 :
    Nat :=
  Nat.add ec59007_951_1_2018 ec59007_951_1_1677

@[reducible] noncomputable def ec59007_951_1_2384 :
    Nat :=
  Nat.add ec59007_951_1_2034 ec59007_951_1_1658

@[reducible] noncomputable def ec59007_951_1_2387 :
    Nat :=
  Nat.add ec59007_951_1_1905 ec59007_951_1_1872

@[reducible] noncomputable def ec59007_951_1_2388 :
    Nat :=
  ec59007_951_1_51 ec59007_951_1_2376

@[reducible] noncomputable def ec59007_951_1_2390 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2375

@[reducible] noncomputable def ec59007_951_1_2391 :
    Nat :=
  Nat.add ec59007_951_1_1718 ec59007_951_1_2006

@[reducible] noncomputable def ec59007_951_1_2393 :
    Nat :=
  Nat.add ec59007_951_1_1912 ec59007_951_1_1866

@[reducible] noncomputable def ec59007_951_1_2394 :
    Nat :=
  Nat.add ec59007_951_1_1880 ec59007_951_1_1902

@[reducible] noncomputable def ec59007_951_1_2395 :
    Nat :=
  Nat.add ec59007_951_1_1888 ec59007_951_1_1897

@[reducible] noncomputable def ec59007_951_1_2399 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2381

@[reducible] noncomputable def ec59007_951_1_2400 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2383

@[reducible] noncomputable def ec59007_951_1_2401 :
    Nat :=
  ec59007_951_1_33 ec59007_951_1_2387

@[reducible] noncomputable def ec59007_951_1_2402 :
    Nat :=
  Nat.add ec59007_951_1_1896 ec59007_951_1_1903

@[reducible] noncomputable def ec59007_951_1_2403 :
    Nat :=
  Nat.add ec59007_951_1_1449 ec59007_951_1_2110

@[reducible] noncomputable def ec59007_951_1_2404 :
    Nat :=
  Nat.add ec59007_951_1_2059 ec59007_951_1_1654

@[reducible] noncomputable def ec59007_951_1_2405 :
    Nat :=
  Nat.add ec59007_951_1_1407 ec59007_951_1_2118

@[reducible] noncomputable def ec59007_951_1_2406 :
    Nat :=
  Nat.add ec59007_951_1_1932 ec59007_951_1_1866

@[reducible] noncomputable def ec59007_951_1_2407 :
    Nat :=
  Nat.add ec59007_951_1_1759 ec59007_951_1_2004

@[reducible] noncomputable def ec59007_951_1_2408 :
    Nat :=
  Nat.add ec59007_951_1_1749 ec59007_951_1_2011

@[reducible] noncomputable def ec59007_951_1_2413 :
    Nat :=
  ec59007_951_1_46 ec59007_951_1_2393

@[reducible] noncomputable def ec59007_951_1_2415 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2391

@[reducible] noncomputable def ec59007_951_1_2416 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2394

@[reducible] noncomputable def ec59007_951_1_2418 :
    Nat :=
  Nat.add ec59007_951_1_1947 ec59007_951_1_1866

@[reducible] noncomputable def ec59007_951_1_2419 :
    Nat :=
  Nat.add ec59007_951_1_1899 ec59007_951_1_1924

@[reducible] noncomputable def ec59007_951_1_2425 :
    Nat :=
  Nat.add ec59007_951_1_1901 ec59007_951_1_1923

@[reducible] noncomputable def ec59007_951_1_2428 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2405

@[reducible] noncomputable def ec59007_951_1_2429 :
    Nat :=
  ec59007_951_1_72 ec59007_951_1_2408

@[reducible] noncomputable def ec59007_951_1_2430 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_2404

@[reducible] noncomputable def ec59007_951_1_2431 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2403

@[reducible] noncomputable def ec59007_951_1_2432 :
    Nat :=
  ec59007_951_1_59 ec59007_951_1_2407

@[reducible] noncomputable def ec59007_951_1_2433 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2402

@[reducible] noncomputable def ec59007_951_1_2436 :
    Nat :=
  ec59007_951_1_46 ec59007_951_1_2406

@[reducible] noncomputable def ec59007_951_1_2437 :
    Nat :=
  Nat.add ec59007_951_1_1730 ec59007_951_1_2052

@[reducible] noncomputable def ec59007_951_1_2438 :
    Nat :=
  Nat.add ec59007_951_1_1895 ec59007_951_1_1929

@[reducible] noncomputable def ec59007_951_1_2439 :
    Nat :=
  Nat.add ec59007_951_1_2058 ec59007_951_1_1693

@[reducible] noncomputable def ec59007_951_1_2440 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2419

@[reducible] noncomputable def ec59007_951_1_2441 :
    Nat :=
  ec59007_951_1_46 ec59007_951_1_2418

@[reducible] noncomputable def ec59007_951_1_2442 :
    Nat :=
  Nat.add ec59007_951_1_1886 ec59007_951_1_1977

@[reducible] noncomputable def ec59007_951_1_2443 :
    Nat :=
  Nat.add ec59007_951_1_1813 ec59007_951_1_2023

@[reducible] noncomputable def ec59007_951_1_2445 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2437

@[reducible] noncomputable def ec59007_951_1_2446 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2439

@[reducible] noncomputable def ec59007_951_1_2447 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2438

@[reducible] noncomputable def ec59007_951_1_2450 :
    Nat :=
  Nat.add ec59007_951_1_1949 ec59007_951_1_1920

@[reducible] noncomputable def ec59007_951_1_2451 :
    Nat :=
  Nat.add ec59007_951_1_2112 ec59007_951_1_1609

@[reducible] noncomputable def ec59007_951_1_2452 :
    Nat :=
  Nat.add ec59007_951_1_1955 ec59007_951_1_1917

@[reducible] noncomputable def ec59007_951_1_2453 :
    Nat :=
  Nat.add ec59007_951_1_1945 ec59007_951_1_1914

@[reducible] noncomputable def ec59007_951_1_2456 :
    Nat :=
  ec59007_951_1_17 ec59007_951_1_2442

@[reducible] noncomputable def ec59007_951_1_2460 :
    Nat :=
  ec59007_951_1_59 ec59007_951_1_2443

@[reducible] noncomputable def ec59007_951_1_2463 :
    Nat :=
  Nat.add ec59007_951_1_1937 ec59007_951_1_1952

@[reducible] noncomputable def ec59007_951_1_2466 :
    Nat :=
  Nat.add ec59007_951_1_1930 ec59007_951_1_1943

@[reducible] noncomputable def ec59007_951_1_2467 :
    Nat :=
  ec59007_951_1_78 ec59007_951_1_2451

@[reducible] noncomputable def ec59007_951_1_2468 :
    Nat :=
  ec59007_951_1_60 ec59007_951_1_2453

@[reducible] noncomputable def ec59007_951_1_2469 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2452

@[reducible] noncomputable def ec59007_951_1_2470 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2450

@[reducible] noncomputable def ec59007_951_1_2471 :
    Nat :=
  Nat.add ec59007_951_1_1496 ec59007_951_1_2164

@[reducible] noncomputable def ec59007_951_1_2472 :
    Nat :=
  Nat.add ec59007_951_1_1577 ec59007_951_1_2140

@[reducible] noncomputable def ec59007_951_1_2473 :
    Nat :=
  Nat.add ec59007_951_1_1808 ec59007_951_1_2063

@[reducible] noncomputable def ec59007_951_1_2482 :
    Nat :=
  Nat.add ec59007_951_1_1944 ec59007_951_1_1964

@[reducible] noncomputable def ec59007_951_1_2484 :
    Nat :=
  Nat.add ec59007_951_1_1615 ec59007_951_1_2138

@[reducible] noncomputable def ec59007_951_1_2485 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2473

@[reducible] noncomputable def ec59007_951_1_2487 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2471

@[reducible] noncomputable def ec59007_951_1_2488 :
    Nat :=
  Nat.add ec59007_951_1_1999 ec59007_951_1_1928

@[reducible] noncomputable def ec59007_951_1_2490 :
    Nat :=
  Nat.add ec59007_951_1_1989 ec59007_951_1_1953

@[reducible] noncomputable def ec59007_951_1_2493 :
    Nat :=
  Nat.add ec59007_951_1_1519 ec59007_951_1_2205

@[reducible] noncomputable def ec59007_951_1_2494 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 386547017318399)) ec59007_951_1_2490

@[reducible] noncomputable def ec59007_951_1_2495 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2488

@[reducible] noncomputable def ec59007_951_1_2497 :
    Nat :=
  Nat.add ec59007_951_1_1995 ec59007_951_1_1970

@[reducible] noncomputable def ec59007_951_1_2498 :
    Nat :=
  Nat.add ec59007_951_1_1882 ec59007_951_1_2056

@[reducible] noncomputable def ec59007_951_1_2499 :
    Nat :=
  Nat.add ec59007_951_1_1646 ec59007_951_1_2161

@[reducible] noncomputable def ec59007_951_1_2500 :
    Nat :=
  ec59007_951_1_81 ec59007_951_1_2493

@[reducible] noncomputable def ec59007_951_1_2501 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14483455)) ec59007_951_1_2497

@[reducible] noncomputable def ec59007_951_1_2502 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2498

@[reducible] noncomputable def ec59007_951_1_2503 :
    Nat :=
  Nat.add ec59007_951_1_1698 ec59007_951_1_2157

@[reducible] noncomputable def ec59007_951_1_2504 :
    Nat :=
  Nat.add ec59007_951_1_2005 ec59007_951_1_1988

@[reducible] noncomputable def ec59007_951_1_2505 :
    Nat :=
  Nat.add ec59007_951_1_2144 ec59007_951_1_1722

@[reducible] noncomputable def ec59007_951_1_2509 :
    Nat :=
  Nat.add ec59007_951_1_1514 ec59007_951_1_2243

@[reducible] noncomputable def ec59007_951_1_2510 :
    Nat :=
  Nat.add ec59007_951_1_1942 ec59007_951_1_2054

@[reducible] noncomputable def ec59007_951_1_2513 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2505

@[reducible] noncomputable def ec59007_951_1_2514 :
    Nat :=
  ec59007_951_1_60 ec59007_951_1_2504

@[reducible] noncomputable def ec59007_951_1_2515 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2503

@[reducible] noncomputable def ec59007_951_1_2516 :
    Nat :=
  Nat.add ec59007_951_1_2265 ec59007_951_1_1459

@[reducible] noncomputable def ec59007_951_1_2517 :
    Nat :=
  Nat.add ec59007_951_1_2020 ec59007_951_1_2000

@[reducible] noncomputable def ec59007_951_1_2518 :
    Nat :=
  ec59007_951_1_56 ec59007_951_1_2509

@[reducible] noncomputable def ec59007_951_1_2519 :
    Nat :=
  Nat.add ec59007_951_1_2046 ec59007_951_1_1984

@[reducible] noncomputable def ec59007_951_1_2521 :
    Nat :=
  ec59007_951_1_79 ec59007_951_1_2517

@[reducible] noncomputable def ec59007_951_1_2524 :
    Nat :=
  Nat.add ec59007_951_1_1625 ec59007_951_1_2246

@[reducible] noncomputable def ec59007_951_1_2528 :
    Nat :=
  Nat.add ec59007_951_1_2033 ec59007_951_1_2013

@[reducible] noncomputable def ec59007_951_1_2529 :
    Nat :=
  Nat.add ec59007_951_1_2027 ec59007_951_1_2021

@[reducible] noncomputable def ec59007_951_1_2530 :
    Nat :=
  Nat.add ec59007_951_1_2017 ec59007_951_1_2026

@[reducible] noncomputable def ec59007_951_1_2532 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4345036799)) ec59007_951_1_2519

@[reducible] noncomputable def ec59007_951_1_2533 :
    Nat :=
  Nat.add ec59007_951_1_2224 ec59007_951_1_1703

@[reducible] noncomputable def ec59007_951_1_2534 :
    Nat :=
  Nat.add ec59007_951_1_2057 ec59007_951_1_2003

@[reducible] noncomputable def ec59007_951_1_2535 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2524

@[reducible] noncomputable def ec59007_951_1_2536 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2530

@[reducible] noncomputable def ec59007_951_1_2537 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2529

@[reducible] noncomputable def ec59007_951_1_2538 :
    Nat :=
  ec59007_951_1_79 ec59007_951_1_2528

@[reducible] noncomputable def ec59007_951_1_2540 :
    Nat :=
  Nat.add ec59007_951_1_2166 ec59007_951_1_1828

@[reducible] noncomputable def ec59007_951_1_2541 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2534

@[reducible] noncomputable def ec59007_951_1_2542 :
    Nat :=
  ec59007_951_1_73 ec59007_951_1_2533

@[reducible] noncomputable def ec59007_951_1_2543 :
    Nat :=
  Nat.add ec59007_951_1_1994 ec59007_951_1_2080

@[reducible] noncomputable def ec59007_951_1_2544 :
    Nat :=
  Nat.add ec59007_951_1_2053 ec59007_951_1_2030

@[reducible] noncomputable def ec59007_951_1_2545 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2540

@[reducible] noncomputable def ec59007_951_1_2546 :
    Nat :=
  Nat.add ec59007_951_1_1679 ec59007_951_1_2259

@[reducible] noncomputable def ec59007_951_1_2547 :
    Nat :=
  Nat.add ec59007_951_1_1973 ec59007_951_1_2100

@[reducible] noncomputable def ec59007_951_1_2548 :
    Nat :=
  ec59007_951_1_31 ec59007_951_1_2543

@[reducible] noncomputable def ec59007_951_1_2549 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2544

@[reducible] noncomputable def ec59007_951_1_2552 :
    Nat :=
  ec59007_951_1_17 ec59007_951_1_2547

@[reducible] noncomputable def ec59007_951_1_2553 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2546

@[reducible] noncomputable def ec59007_951_1_2555 :
    Nat :=
  Nat.add ec59007_951_1_1935 ec59007_951_1_2150

@[reducible] noncomputable def ec59007_951_1_2556 :
    Nat :=
  Nat.add ec59007_951_1_2111 ec59007_951_1_2001

@[reducible] noncomputable def ec59007_951_1_2559 :
    Nat :=
  Nat.add ec59007_951_1_2215 ec59007_951_1_1885

@[reducible] noncomputable def ec59007_951_1_2561 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2556

@[reducible] noncomputable def ec59007_951_1_2562 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2559

@[reducible] noncomputable def ec59007_951_1_2564 :
    Nat :=
  Nat.add ec59007_951_1_1883 ec59007_951_1_2236

@[reducible] noncomputable def ec59007_951_1_2565 :
    Nat :=
  Nat.add ec59007_951_1_1974 ec59007_951_1_2168

@[reducible] noncomputable def ec59007_951_1_2567 :
    Nat :=
  Nat.add ec59007_951_1_2271 ec59007_951_1_1796

@[reducible] noncomputable def ec59007_951_1_2568 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2564

@[reducible] noncomputable def ec59007_951_1_2569 :
    Nat :=
  ec59007_951_1_24 ec59007_951_1_2565

@[reducible] noncomputable def ec59007_951_1_2575 :
    Nat :=
  Nat.add ec59007_951_1_1734 ec59007_951_1_2300

@[reducible] noncomputable def ec59007_951_1_2576 :
    Nat :=
  ec59007_951_1_33 ec59007_951_1_2567

@[reducible] noncomputable def ec59007_951_1_2585 :
    Nat :=
  Nat.add ec59007_951_1_2292 ec59007_951_1_1777

@[reducible] noncomputable def ec59007_951_1_2587 :
    Nat :=
  ec59007_951_1_46 ec59007_951_1_2575

@[reducible] noncomputable def ec59007_951_1_2588 :
    Nat :=
  Nat.add ec59007_951_1_1982 ec59007_951_1_2213

@[reducible] noncomputable def ec59007_951_1_2591 :
    Nat :=
  ec59007_951_1_39 ec59007_951_1_2585

@[reducible] noncomputable def ec59007_951_1_2592 :
    Nat :=
  Nat.add ec59007_951_1_1720 ec59007_951_1_2340

@[reducible] noncomputable def ec59007_951_1_2593 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 220)) ec59007_951_1_2588

@[reducible] noncomputable def ec59007_951_1_2594 :
    Nat :=
  Nat.add ec59007_951_1_1996 ec59007_951_1_2221

@[reducible] noncomputable def ec59007_951_1_2596 :
    Nat :=
  Nat.add ec59007_951_1_2272 ec59007_951_1_1910

@[reducible] noncomputable def ec59007_951_1_2597 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2592

@[reducible] noncomputable def ec59007_951_1_2600 :
    Nat :=
  ec59007_951_1_77 ec59007_951_1_2594

@[reducible] noncomputable def ec59007_951_1_2601 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2596

@[reducible] noncomputable def ec59007_951_1_2602 :
    Nat :=
  Nat.add ec59007_951_1_1868 ec59007_951_1_2297

@[reducible] noncomputable def ec59007_951_1_2603 :
    Nat :=
  Nat.add ec59007_951_1_1992 ec59007_951_1_2247

@[reducible] noncomputable def ec59007_951_1_2604 :
    Nat :=
  Nat.add ec59007_951_1_2069 ec59007_951_1_2183

@[reducible] noncomputable def ec59007_951_1_2605 :
    Nat :=
  Nat.add ec59007_951_1_2007 ec59007_951_1_2242

@[reducible] noncomputable def ec59007_951_1_2606 :
    Nat :=
  Nat.add ec59007_951_1_2102 ec59007_951_1_2127

@[reducible] noncomputable def ec59007_951_1_2607 :
    Nat :=
  Nat.add ec59007_951_1_2032 ec59007_951_1_2222

@[reducible] noncomputable def ec59007_951_1_2608 :
    Nat :=
  Nat.add ec59007_951_1_1802 ec59007_951_1_2352

@[reducible] noncomputable def ec59007_951_1_2609 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2602

@[reducible] noncomputable def ec59007_951_1_2610 :
    Nat :=
  Nat.add ec59007_951_1_2036 ec59007_951_1_2230

@[reducible] noncomputable def ec59007_951_1_2611 :
    Nat :=
  Nat.add ec59007_951_1_2338 ec59007_951_1_1846

@[reducible] noncomputable def ec59007_951_1_2612 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2604

@[reducible] noncomputable def ec59007_951_1_2613 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2607

@[reducible] noncomputable def ec59007_951_1_2614 :
    Nat :=
  ec59007_951_1_69 ec59007_951_1_2605

@[reducible] noncomputable def ec59007_951_1_2616 :
    Nat :=
  ec59007_951_1_46 ec59007_951_1_2608

@[reducible] noncomputable def ec59007_951_1_2617 :
    Nat :=
  Nat.add ec59007_951_1_2085 ec59007_951_1_2180

@[reducible] noncomputable def ec59007_951_1_2619 :
    Nat :=
  Nat.add ec59007_951_1_1951 ec59007_951_1_2284

@[reducible] noncomputable def ec59007_951_1_2620 :
    Nat :=
  Nat.add ec59007_951_1_2153 ec59007_951_1_2101

@[reducible] noncomputable def ec59007_951_1_2622 :
    Nat :=
  ec59007_951_1_84 ec59007_951_1_2611

@[reducible] noncomputable def ec59007_951_1_2623 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2610

@[reducible] noncomputable def ec59007_951_1_2624 :
    Nat :=
  Nat.add ec59007_951_1_2028 ec59007_951_1_2260

@[reducible] noncomputable def ec59007_951_1_2625 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2619

@[reducible] noncomputable def ec59007_951_1_2626 :
    Nat :=
  ec59007_951_1_69 ec59007_951_1_2624

@[reducible] noncomputable def ec59007_951_1_2629 :
    Nat :=
  Nat.add ec59007_951_1_1851 ec59007_951_1_2395

@[reducible] noncomputable def ec59007_951_1_2634 :
    Nat :=
  Nat.add ec59007_951_1_2518 ec59007_951_1_1423

@[reducible] noncomputable def ec59007_951_1_2635 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2629

@[reducible] noncomputable def ec59007_951_1_2636 :
    Nat :=
  Nat.add ec59007_951_1_1848 ec59007_951_1_2425

@[reducible] noncomputable def ec59007_951_1_2637 :
    Nat :=
  Nat.add ec59007_951_1_1913 ec59007_951_1_2384

@[reducible] noncomputable def ec59007_951_1_2638 :
    Nat :=
  ec59007_951_1_46 ec59007_951_1_2636

@[reducible] noncomputable def ec59007_951_1_2647 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2637

@[reducible] noncomputable def ec59007_951_1_2648 :
    Nat :=
  Nat.add ec59007_951_1_2373 ec59007_951_1_1986

@[reducible] noncomputable def ec59007_951_1_2650 :
    Nat :=
  Nat.add ec59007_951_1_2117 ec59007_951_1_2263

@[reducible] noncomputable def ec59007_951_1_2652 :
    Nat :=
  ec59007_951_1_36 ec59007_951_1_2648

@[reducible] noncomputable def ec59007_951_1_2653 :
    Nat :=
  Nat.add ec59007_951_1_2227 ec59007_951_1_2170

@[reducible] noncomputable def ec59007_951_1_2654 :
    Nat :=
  Nat.add ec59007_951_1_1876 ec59007_951_1_2472

@[reducible] noncomputable def ec59007_951_1_2655 :
    Nat :=
  Nat.add ec59007_951_1_1900 ec59007_951_1_2463

@[reducible] noncomputable def ec59007_951_1_2656 :
    Nat :=
  Nat.add ec59007_951_1_2229 ec59007_951_1_2191

@[reducible] noncomputable def ec59007_951_1_2659 :
    Nat :=
  Nat.add ec59007_951_1_1916 ec59007_951_1_2466

@[reducible] noncomputable def ec59007_951_1_2660 :
    Nat :=
  Nat.add ec59007_951_1_2162 ec59007_951_1_2257

@[reducible] noncomputable def ec59007_951_1_2661 :
    Nat :=
  ec59007_951_1_46 ec59007_951_1_2655

@[reducible] noncomputable def ec59007_951_1_2662 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2659

@[reducible] noncomputable def ec59007_951_1_2663 :
    Nat :=
  Nat.add ec59007_951_1_2139 ec59007_951_1_2283

@[reducible] noncomputable def ec59007_951_1_2664 :
    Nat :=
  Nat.add ec59007_951_1_2326 ec59007_951_1_2092

@[reducible] noncomputable def ec59007_951_1_2666 :
    Nat :=
  Nat.add ec59007_951_1_1938 ec59007_951_1_2482

@[reducible] noncomputable def ec59007_951_1_2669 :
    Nat :=
  ec59007_951_1_62 ec59007_951_1_2666

@[reducible] noncomputable def ec59007_951_1_2671 :
    Nat :=
  Nat.add ec59007_951_1_2042 ec59007_951_1_2467

@[reducible] noncomputable def ec59007_951_1_2673 :
    Nat :=
  Nat.add ec59007_951_1_2372 ec59007_951_1_2158

@[reducible] noncomputable def ec59007_951_1_2674 :
    Nat :=
  Nat.add ec59007_951_1_2256 ec59007_951_1_2281

@[reducible] noncomputable def ec59007_951_1_2675 :
    Nat :=
  Nat.add ec59007_951_1_2333 ec59007_951_1_2220

@[reducible] noncomputable def ec59007_951_1_2676 :
    Nat :=
  Nat.add ec59007_951_1_2469 ec59007_951_1_2084

@[reducible] noncomputable def ec59007_951_1_2682 :
    Nat :=
  Nat.add ec59007_951_1_2159 ec59007_951_1_2399

@[reducible] noncomputable def ec59007_951_1_2686 :
    Nat :=
  Nat.add ec59007_951_1_2174 ec59007_951_1_2429

@[reducible] noncomputable def ec59007_951_1_2688 :
    Nat :=
  Nat.add ec59007_951_1_2267 ec59007_951_1_2330

@[reducible] noncomputable def ec59007_951_1_2703 :
    Nat :=
  Nat.add ec59007_951_1_2262 ec59007_951_1_2382

@[reducible] noncomputable def ec59007_951_1_2705 :
    Nat :=
  Nat.add ec59007_951_1_2131 ec59007_951_1_2500

@[reducible] noncomputable def ec59007_951_1_2707 :
    Nat :=
  Nat.add ec59007_951_1_2219 ec59007_951_1_2456

@[reducible] noncomputable def ec59007_951_1_2708 :
    Nat :=
  Nat.add ec59007_951_1_2487 ec59007_951_1_2171

@[reducible] noncomputable def ec59007_951_1_2711 :
    Nat :=
  Nat.add ec59007_951_1_2280 ec59007_951_1_2400

@[reducible] noncomputable def ec59007_951_1_2712 :
    Nat :=
  Nat.add ec59007_951_1_2322 ec59007_951_1_2369

@[reducible] noncomputable def ec59007_951_1_2716 :
    Nat :=
  Nat.add ec59007_951_1_2343 ec59007_951_1_2356

@[reducible] noncomputable def ec59007_951_1_2718 :
    Nat :=
  Nat.add ec59007_951_1_2552 ec59007_951_1_2103

@[reducible] noncomputable def ec59007_951_1_2719 :
    Nat :=
  Nat.add ec59007_951_1_2163 ec59007_951_1_2535

@[reducible] noncomputable def ec59007_951_1_2720 :
    Nat :=
  Nat.add ec59007_951_1_2328 ec59007_951_1_2436

@[reducible] noncomputable def ec59007_951_1_2721 :
    Nat :=
  Nat.add ec59007_951_1_2287 ec59007_951_1_2484

@[reducible] noncomputable def ec59007_951_1_2722 :
    Nat :=
  Nat.add ec59007_951_1_2196 ec59007_951_1_2542

@[reducible] noncomputable def ec59007_951_1_2723 :
    Nat :=
  Nat.add ec59007_951_1_2541 ec59007_951_1_2192

@[reducible] noncomputable def ec59007_951_1_2725 :
    Nat :=
  Nat.add ec59007_951_1_2371 ec59007_951_1_2430

@[reducible] noncomputable def ec59007_951_1_2728 :
    Nat :=
  Nat.add ec59007_951_1_2390 ec59007_951_1_2416

@[reducible] noncomputable def ec59007_951_1_2729 :
    Nat :=
  Nat.add ec59007_951_1_2378 ec59007_951_1_2428

@[reducible] noncomputable def ec59007_951_1_2732 :
    Nat :=
  Nat.add ec59007_951_1_2460 ec59007_951_1_2379

@[reducible] noncomputable def ec59007_951_1_2733 :
    Nat :=
  Nat.add ec59007_951_1_2441 ec59007_951_1_2413

@[reducible] noncomputable def ec59007_951_1_2734 :
    Nat :=
  Nat.add ec59007_951_1_2329 ec59007_951_1_2499

@[reducible] noncomputable def ec59007_951_1_2736 :
    Nat :=
  Nat.add ec59007_951_1_2160 ec59007_951_1_2568

@[reducible] noncomputable def ec59007_951_1_2742 :
    Nat :=
  Nat.add ec59007_951_1_2562 ec59007_951_1_2238

@[reducible] noncomputable def ec59007_951_1_2744 :
    Nat :=
  Nat.add ec59007_951_1_2485 ec59007_951_1_2432

@[reducible] noncomputable def ec59007_951_1_2759 :
    Nat :=
  Nat.add ec59007_951_1_2288 ec59007_951_1_2555

@[reducible] noncomputable def ec59007_951_1_2761 :
    Nat :=
  Nat.add ec59007_951_1_2433 ec59007_951_1_2514

@[reducible] noncomputable def ec59007_951_1_2763 :
    Nat :=
  Nat.add ec59007_951_1_2468 ec59007_951_1_2494

@[reducible] noncomputable def ec59007_951_1_2766 :
    Nat :=
  Nat.add ec59007_951_1_2613 ec59007_951_1_2226

@[reducible] noncomputable def ec59007_951_1_2768 :
    Nat :=
  Nat.add ec59007_951_1_2055 ec59007_951_1_2664

@[reducible] noncomputable def ec59007_951_1_2786 :
    Nat :=
  Nat.add ec59007_951_1_2359 ec59007_951_1_2593

@[reducible] noncomputable def ec59007_951_1_2787 :
    Nat :=
  Nat.add ec59007_951_1_2501 ec59007_951_1_2521

@[reducible] noncomputable def ec59007_951_1_2788 :
    Nat :=
  Nat.add ec59007_951_1_2576 ec59007_951_1_2401

@[reducible] noncomputable def ec59007_951_1_2789 :
    Nat :=
  Nat.add ec59007_951_1_2536 ec59007_951_1_2502

@[reducible] noncomputable def ec59007_951_1_2791 :
    Nat :=
  Nat.add ec59007_951_1_2647 ec59007_951_1_2255

@[reducible] noncomputable def ec59007_951_1_2794 :
    Nat :=
  Nat.add ec59007_951_1_2354 ec59007_951_1_2620

@[reducible] noncomputable def ec59007_951_1_2798 :
    Nat :=
  Nat.add ec59007_951_1_2635 ec59007_951_1_2347

@[reducible] noncomputable def ec59007_951_1_2799 :
    Nat :=
  Nat.add ec59007_951_1_2538 ec59007_951_1_2549

@[reducible] noncomputable def ec59007_951_1_2800 :
    Nat :=
  Nat.add ec59007_951_1_2622 ec59007_951_1_2415

@[reducible] noncomputable def ec59007_951_1_2802 :
    Nat :=
  Nat.add ec59007_951_1_2447 ec59007_951_1_2612

@[reducible] noncomputable def ec59007_951_1_2807 :
    Nat :=
  Nat.add ec59007_951_1_2545 ec59007_951_1_2553

@[reducible] noncomputable def ec59007_951_1_2809 :
    Nat :=
  Nat.add ec59007_951_1_2327 ec59007_951_1_2653

@[reducible] noncomputable def ec59007_951_1_2811 :
    Nat :=
  Nat.add ec59007_951_1_2591 ec59007_951_1_2513

@[reducible] noncomputable def ec59007_951_1_2812 :
    Nat :=
  Nat.add ec59007_951_1_2597 ec59007_951_1_2515

@[reducible] noncomputable def ec59007_951_1_2815 :
    Nat :=
  Nat.add ec59007_951_1_2141 ec59007_951_1_2711

@[reducible] noncomputable def ec59007_951_1_2816 :
    Nat :=
  Nat.add ec59007_951_1_2446 ec59007_951_1_2656

@[reducible] noncomputable def ec59007_951_1_2817 :
    Nat :=
  Nat.add ec59007_951_1_2470 ec59007_951_1_2650

@[reducible] noncomputable def ec59007_951_1_2819 :
    Nat :=
  Nat.add ec59007_951_1_2662 ec59007_951_1_2440

@[reducible] noncomputable def ec59007_951_1_2821 :
    Nat :=
  Nat.add ec59007_951_1_2609 ec59007_951_1_2548

@[reducible] noncomputable def ec59007_951_1_2822 :
    Nat :=
  Nat.add ec59007_951_1_2071 ec59007_951_1_2729

@[reducible] noncomputable def ec59007_951_1_2825 :
    Nat :=
  Nat.add ec59007_951_1_2304 ec59007_951_1_2682

@[reducible] noncomputable def ec59007_951_1_2826 :
    Nat :=
  Nat.add ec59007_951_1_2334 ec59007_951_1_2676

@[reducible] noncomputable def ec59007_951_1_2827 :
    Nat :=
  Nat.add ec59007_951_1_2600 ec59007_951_1_2561

@[reducible] noncomputable def ec59007_951_1_2829 :
    Nat :=
  Nat.add ec59007_951_1_2264 ec59007_951_1_2705

@[reducible] noncomputable def ec59007_951_1_2831 :
    Nat :=
  Nat.add ec59007_951_1_2660 ec59007_951_1_2510

@[reducible] noncomputable def ec59007_951_1_2833 :
    Nat :=
  Nat.add ec59007_951_1_2587 ec59007_951_1_2616

@[reducible] noncomputable def ec59007_951_1_2834 :
    Nat :=
  Nat.add ec59007_951_1_2388 ec59007_951_1_2688

@[reducible] noncomputable def ec59007_951_1_2836 :
    Nat :=
  Nat.add ec59007_951_1_2532 ec59007_951_1_2663

@[reducible] noncomputable def ec59007_951_1_2839 :
    Nat :=
  Nat.add ec59007_951_1_2495 ec59007_951_1_2674

@[reducible] noncomputable def ec59007_951_1_2840 :
    Nat :=
  Nat.add ec59007_951_1_2603 ec59007_951_1_2626

@[reducible] noncomputable def ec59007_951_1_2845 :
    Nat :=
  Nat.add ec59007_951_1_2625 ec59007_951_1_2623

@[reducible] noncomputable def ec59007_951_1_2848 :
    Nat :=
  Nat.add ec59007_951_1_2345 ec59007_951_1_2728

@[reducible] noncomputable def ec59007_951_1_2857 :
    Nat :=
  Nat.add ec59007_951_1_2638 ec59007_951_1_2661

@[reducible] noncomputable def ec59007_951_1_2859 :
    Nat :=
  Nat.add ec59007_951_1_2370 ec59007_951_1_2759

@[reducible] noncomputable def ec59007_951_1_2861 :
    Nat :=
  Nat.add ec59007_951_1_2331 ec59007_951_1_2763

@[reducible] noncomputable def ec59007_951_1_2862 :
    Nat :=
  Nat.add ec59007_951_1_2431 ec59007_951_1_2742

@[reducible] noncomputable def ec59007_951_1_2863 :
    Nat :=
  Nat.add ec59007_951_1_2537 ec59007_951_1_2718

@[reducible] noncomputable def ec59007_951_1_2867 :
    Nat :=
  Nat.add ec59007_951_1_2445 ec59007_951_1_2761

@[reducible] noncomputable def ec59007_951_1_2868 :
    Nat :=
  Nat.add ec59007_951_1_2601 ec59007_951_1_2708

@[reducible] noncomputable def ec59007_951_1_2871 :
    Nat :=
  Nat.add ec59007_951_1_2258 ec59007_951_1_2800

@[reducible] noncomputable def ec59007_951_1_2873 :
    Nat :=
  Nat.add ec59007_951_1_2673 ec59007_951_1_2671

@[reducible] noncomputable def ec59007_951_1_2874 :
    Nat :=
  Nat.add ec59007_951_1_2652 ec59007_951_1_2707

@[reducible] noncomputable def ec59007_951_1_2877 :
    Nat :=
  Nat.add ec59007_951_1_2303 ec59007_951_1_2811

@[reducible] noncomputable def ec59007_951_1_2890 :
    Nat :=
  Nat.add ec59007_951_1_2634 ec59007_951_1_2768

@[reducible] noncomputable def ec59007_951_1_2891 :
    Nat :=
  Nat.add ec59007_951_1_2569 ec59007_951_1_2798

@[reducible] noncomputable def ec59007_951_1_2893 :
    Nat :=
  Nat.add ec59007_951_1_2516 ec59007_951_1_2822

@[reducible] noncomputable def ec59007_951_1_2897 :
    Nat :=
  Nat.add ec59007_951_1_2723 ec59007_951_1_2712

@[reducible] noncomputable def ec59007_951_1_2899 :
    Nat :=
  Nat.add ec59007_951_1_2716 ec59007_951_1_2725

@[reducible] noncomputable def ec59007_951_1_2902 :
    Nat :=
  Nat.add ec59007_951_1_2720 ec59007_951_1_2733

@[reducible] noncomputable def ec59007_951_1_2903 :
    Nat :=
  Nat.add ec59007_951_1_2606 ec59007_951_1_2817

@[reducible] noncomputable def ec59007_951_1_2904 :
    Nat :=
  Nat.add ec59007_951_1_2614 ec59007_951_1_2819

@[reducible] noncomputable def ec59007_951_1_2905 :
    Nat :=
  Nat.add ec59007_951_1_2380 ec59007_951_1_2857

@[reducible] noncomputable def ec59007_951_1_2907 :
    Nat :=
  Nat.add ec59007_951_1_2669 ec59007_951_1_2802

@[reducible] noncomputable def ec59007_951_1_2909 :
    Nat :=
  Nat.add ec59007_951_1_2617 ec59007_951_1_2831

@[reducible] noncomputable def ec59007_951_1_2913 :
    Nat :=
  Nat.add ec59007_951_1_2654 ec59007_951_1_2815

@[reducible] noncomputable def ec59007_951_1_2914 :
    Nat :=
  Nat.add ec59007_951_1_2799 ec59007_951_1_2675

@[reducible] noncomputable def ec59007_951_1_2919 :
    Nat :=
  Nat.add ec59007_951_1_2744 ec59007_951_1_2786

@[reducible] noncomputable def ec59007_951_1_2920 :
    Nat :=
  Nat.add ec59007_951_1_2686 ec59007_951_1_2827

@[reducible] noncomputable def ec59007_951_1_2927 :
    Nat :=
  Nat.add ec59007_951_1_2722 ec59007_951_1_2809

@[reducible] noncomputable def ec59007_951_1_2945 :
    Nat :=
  Nat.add ec59007_951_1_2787 ec59007_951_1_2789

@[reducible] noncomputable def ec59007_951_1_2946 :
    Nat :=
  Nat.add ec59007_951_1_2703 ec59007_951_1_2839

@[reducible] noncomputable def ec59007_951_1_2948 :
    Nat :=
  Nat.add ec59007_951_1_2719 ec59007_951_1_2833

@[reducible] noncomputable def ec59007_951_1_2949 :
    Nat :=
  Nat.add ec59007_951_1_2821 ec59007_951_1_2736

@[reducible] noncomputable def ec59007_951_1_2950 :
    Nat :=
  Nat.add ec59007_951_1_2812 ec59007_951_1_2766

@[reducible] noncomputable def ec59007_951_1_2951 :
    Nat :=
  Nat.add ec59007_951_1_2721 ec59007_951_1_2836

@[reducible] noncomputable def ec59007_951_1_2953 :
    Nat :=
  Nat.add ec59007_951_1_2732 ec59007_951_1_2840

@[reducible] noncomputable def ec59007_951_1_2959 :
    Nat :=
  Nat.add ec59007_951_1_2791 ec59007_951_1_2845

@[reducible] noncomputable def ec59007_951_1_2964 :
    Nat :=
  Nat.add ec59007_951_1_2834 ec59007_951_1_2826

@[reducible] noncomputable def ec59007_951_1_2966 :
    Nat :=
  Nat.add ec59007_951_1_2794 ec59007_951_1_2859

@[reducible] noncomputable def ec59007_951_1_2969 :
    Nat :=
  Nat.add ec59007_951_1_2788 ec59007_951_1_2871

@[reducible] noncomputable def ec59007_951_1_2972 :
    Nat :=
  Nat.add ec59007_951_1_2807 ec59007_951_1_2868

@[reducible] noncomputable def ec59007_951_1_2973 :
    Nat :=
  Nat.add ec59007_951_1_2861 ec59007_951_1_2829

@[reducible] noncomputable def ec59007_951_1_2977 :
    Nat :=
  Nat.add ec59007_951_1_2734 ec59007_951_1_2897

@[reducible] noncomputable def ec59007_951_1_3014 :
    Nat :=
  Nat.add ec59007_951_1_2877 ec59007_951_1_2862

@[reducible] noncomputable def ec59007_951_1_3028 :
    Nat :=
  Nat.add ec59007_951_1_2825 ec59007_951_1_2919

@[reducible] noncomputable def ec59007_951_1_3032 :
    Nat :=
  Nat.add ec59007_951_1_2873 ec59007_951_1_2899

@[reducible] noncomputable def ec59007_951_1_3035 :
    Nat :=
  Nat.add ec59007_951_1_2867 ec59007_951_1_2914

@[reducible] noncomputable def ec59007_951_1_3036 :
    Nat :=
  Nat.add ec59007_951_1_2874 ec59007_951_1_2902

@[reducible] noncomputable def ec59007_951_1_3038 :
    Nat :=
  Nat.add ec59007_951_1_2816 ec59007_951_1_2953

@[reducible] noncomputable def ec59007_951_1_3040 :
    Nat :=
  Nat.add ec59007_951_1_2848 ec59007_951_1_2945

@[reducible] noncomputable def ec59007_951_1_3041 :
    Nat :=
  Nat.add ec59007_951_1_2893 ec59007_951_1_2903

@[reducible] noncomputable def ec59007_951_1_3042 :
    Nat :=
  Nat.add ec59007_951_1_2863 ec59007_951_1_2948

@[reducible] noncomputable def ec59007_951_1_3050 :
    Nat :=
  Nat.add ec59007_951_1_2891 ec59007_951_1_2949

@[reducible] noncomputable def ec59007_951_1_3052 :
    Nat :=
  Nat.add ec59007_951_1_2905 ec59007_951_1_2920

@[reducible] noncomputable def ec59007_951_1_3056 :
    Nat :=
  Nat.add ec59007_951_1_2904 ec59007_951_1_2950

@[reducible] noncomputable def ec59007_951_1_3065 :
    Nat :=
  Nat.add ec59007_951_1_2890 ec59007_951_1_2964

@[reducible] noncomputable def ec59007_951_1_3069 :
    Nat :=
  Nat.add ec59007_951_1_2907 ec59007_951_1_2959

@[reducible] noncomputable def ec59007_951_1_3097 :
    Nat :=
  Nat.add ec59007_951_1_2946 ec59007_951_1_2973

@[reducible] noncomputable def ec59007_951_1_3103 :
    Nat :=
  Nat.add ec59007_951_1_2927 ec59007_951_1_3014

@[reducible] noncomputable def ec59007_951_1_3109 :
    Nat :=
  Nat.add ec59007_951_1_2969 ec59007_951_1_2972

@[reducible] noncomputable def ec59007_951_1_3117 :
    Nat :=
  Nat.add ec59007_951_1_2913 ec59007_951_1_3042

@[reducible] noncomputable def ec59007_951_1_3134 :
    Nat :=
  Nat.add ec59007_951_1_2951 ec59007_951_1_3040

@[reducible] noncomputable def ec59007_951_1_3171 :
    Nat :=
  Nat.add ec59007_951_1_2977 ec59007_951_1_3035

@[reducible] noncomputable def ec59007_951_1_3175 :
    Nat :=
  Nat.add ec59007_951_1_2966 ec59007_951_1_3050

@[reducible] noncomputable def ec59007_951_1_3177 :
    Nat :=
  Nat.add ec59007_951_1_3028 ec59007_951_1_3056

@[reducible] noncomputable def ec59007_951_1_3178 :
    Nat :=
  Nat.add ec59007_951_1_3052 ec59007_951_1_3036

@[reducible] noncomputable def ec59007_951_1_3179 :
    Nat :=
  Nat.add ec59007_951_1_3038 ec59007_951_1_3069

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

section
-- module Solutions.OAIQ842AE.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

variable (v : Profile) {X I : Type} [Fintype I]

variable [Finite X]

def flex : FlexPrice Plane (trivAV ℂ) where
  val := fee v
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · simp [fee_eq_log _ _ h, h]
  val_tmul := by
    intro X Y _ _ L M T U
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_eq_expBot, expBot_add, exp_fee, exp_fee, exp_fee, v.mul]
  val_smul := by
    intro X _ L c T
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases eq_or_ne c 0 with rfl | h
    · simp [fee_zero]
    rw [trivAV_eq_one h, logBot_one, zero_add, ← expBot_eq_expBot, exp_fee, exp_fee]
    refine (v.smul_le ..).antisymm ?_
    simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rcases isEmpty_or_nonempty X with hX | hX
    · have hU : U = 0 := funext (by simp [h])
      simp [hU, fee_zero]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    exact v.mono ((L.res_iff M ..).mpr ⟨f, hf, h⟩)

lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  · -- Restrict to a single summand.
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      -- Homogeneity from Conic (also immediate by scaling back).
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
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

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

/-! ## Global cable compatibility -/

def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end


