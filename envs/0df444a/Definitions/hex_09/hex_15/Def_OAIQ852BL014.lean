-- Prove2me | Definitions.hex_09.hex_15.Def_OAIQ852BL014
-- name    : OAIQ852BL014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T02:48:59.012645+00:00
-- url     : https://prove2.me/theorems/091518b3-b855-5c5b-be11-37ecd2b3ae90
-- title:
--   Definitions bundle OAIQ852BL014 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 695 declarations of OpenAI's Lean: 649 definitions, 1 inductive type or structure and 45 theorems. The definitions and types are `OAI.NumberTheory.Beal.Calibration.SweepData.Tags.encoded`, `OAI.NumberTheory.Beal.Calibration.SweepData.Tags.initial`, `OAI.NumberTheory.Beal.Calibration.SweepData.Tags.padded`, `OAI.NumberTheory.Beal.Calibration.SweepData.Tags.winnings`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_100`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_101`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_102`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_104`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_106`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_107`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_109`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_111`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_115`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_116`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_120`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_121`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_122`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_127`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_128`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_131`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_135`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_136`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_137`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_138`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_139`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_140`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_141`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_142`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_145`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_146`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_147`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_148`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_149`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_150`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_151`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_154`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_155`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_156`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_158`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_159` and 610 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Bose_Branch`, `Beal_Bose_Shears`, `Beal_Bose_WeightedPowers`, `Beal_Bose_Zoom`, `Beal_Calibration_SweepDither`, `Beal_Calibration_Taper`, `Beal_Degree_Penalty`, `Beal_Segre_Thermal`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`.
--
--   **Imports.** It imports the bundles `OAIQ852BL010` and `OAIQ852BL011` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ852BL016`; the statements `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_620_q852`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_629_q852`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_631_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_ec76338_5845_1_438`, `OAI_NumberTheory_Beal_NeutralSubstitution_ec76338_5845_1_438_q852`, `OAI_NumberTheory_Beal_Width_pricing_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mix_fast_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.value_near_q852` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy_q852`; the proofs of `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_620_q852`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_629_q852`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_631_q852`, `OAI_NumberTheory_Beal_Jets_jets_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_ec76338_5845_1_438`, `OAI_NumberTheory_Beal_NeutralSubstitution_ec76338_5845_1_438_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_rule`, `OAI_NumberTheory_Beal_Segre_saturated_q852`, `OAI_NumberTheory_Beal_Spectral_inequality`, `OAI_NumberTheory_Beal_Width_Pricing_eventual_q852`, `OAI_NumberTheory_Beal_Width_pricing_q852`, `OAI_NumberTheory_ExtendedRiemannHypothesis_ColdPrice_exists_pf_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mix_fast_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.value_near_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy_q852` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Deriv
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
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
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Definitions.hex_dd.hex_4e.Def_OAIQ852BL011

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

/-! ### Dropping labels -/

namespace Profile

variable (v : Profile) {s t : Finset Plane}

/-! ### TP upper bound -/

variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}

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
-- module Solutions.OAIQ852BL.Beal_Bose_WeightedPowers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)

section witness
variable {M : Leg L.lab E} (hM : M.Closed)

def eval (e : E) : hM.subring →+* B :=
  (Pi.evalRingHom (fun _ => B) e).comp hM.subring.subtype

def Presents (u : B) (x : E → S.X (L.S i)) (x' : S.X hM.subring) : Prop :=
  ∀ e, S.map (eval hM e) x' = S.scale u (S.map (L.S i).subtype (x e))

end witness

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Shears
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}

section

open Real Filter Topology
variable {E F : Type} [Finite E]

def fee_p0 (L : LocalModel B p) (S : Shape) (a c : Plane) (i : ι B) : ℝ :=
  Nat.card S.D * boseCost (dist a c) (-log (L.threshold i))

end

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Branch
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology

variable [Costs] (L : LocalModel B p) (I : Sector) {m : ℕ} {h s : ℝ}

def corr (h s : ℝ) := L.pot I h s + I.mass*h*log s

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Zoom
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] (L : LocalModel B p) (I : Sector)

def shape (b x : ℝ) := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹

open _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.Radial

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepDither
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {s : SweepData K q A J}
variable (n : Noise K) (t : s.Tags L)

namespace Tags

def initial : s.OnBoth n L :=
  s.noisy n L ⊔ (t.markers ⊔ s.basal L).prod (s.noiseTap n L s.base)

/-- Read tags on `C`-rows of noise, for some array of depths. -/
def encoded (d : A → J → ℝ) : s.OnNoise n L :=
  Finset.univ.sup fun i => Finset.univ.sup fun a => (s.labels a).sup fun j =>
    (t.probe j (d a j)).read fun _ z =>
      modO t.N (((s.reb j).C *ᵥ n.vec i z) a)

/-- On individual noise letters, base taps and full tags. -/
def winnings (H : ℝ) : s.OnNoise n L :=
  Read.pi (fun p : Fin q × A => s.atomTap n L ⊔ t.single n H p.2)

variable {n t} {g : Rate} {c e H : ℝ}
variable {y : W.Val (fun _ => s.Assign n)} {z : W.Val (fun _ => Fin q × A → n.α)}

open ProbeCalculus.World

def padded (n : Noise K) (t : s.Tags L) (H : ℝ) : s.OnBoth n L :=
  t.initial n ⊔ (t.encoded n (fun _ _ => H)).right (fun _ => s.P.env)

end Tags
end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Taper
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)

namespace Taper

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A)
    {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_49 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.System.W K ec_h0 ec_h1 O v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_50 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_51 :
    Real → Real → Real :=
  ec37776_1378_1_29 (@instHMul.{0} Real Real.instMul)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_52 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (U t : Real) ↦ @OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_53 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec37776_1378_1_37

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_54 :
    Real → Real → Real :=
  ec37776_1378_1_30 (@instHSub.{0} Real Real.instSub)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_55 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real ec37776_1378_1_37

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_56 :
    Real → Real → Real :=
  ec37776_1378_1_32 (@instHAdd.{0} Real Real.instAdd)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_58 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s q A S

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_60 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne.{0} Real ec37776_1378_1_50

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_61 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_62 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.weight.{0} K ec_h0 ec_h1 (@OAI.NumberTheory.Transcendence.Arith.FinPlace.place.{0} K ec_h0 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_63 :
    Real → Real → Real :=
  ec37776_1378_1_29 (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_64 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec37776_1378_1_14))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_65 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A ec_h5) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @OAI.NumberTheory.Beal.Calibration.State.marks K ec_h0 ec_h1 s q A S ec_h5

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_66 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec37776_1378_1_53

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_67 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S ec_h5

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_68 :
    Real → Real → Real :=
  ec37776_1378_1_34 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_69 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A ec_h5) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S ec_h5

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_70 :
    Real :=
  @Int.rawCast.{0} Real ec37776_1378_1_50 (Int.negOfNat (nat_lit 1))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_73 :
    Real :=
  @Nat.rawCast.{0} Real ec37776_1378_1_60 (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_74 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ @OAI.NumberTheory.Beal.Calibration.Taper.gain K ec_h0 ec_h1 s q A ec_h5 S H t

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_76 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_77 :
    Real :=
  @Nat.rawCast.{0} Real ec37776_1378_1_64 (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_78 :
    Real :=
  @Nat.rawCast.{0} Real ec37776_1378_1_66 (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_79 :
    Real :=
  ec37776_1378_1_11 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec37776_1378_1_14)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
theorem ec37776_1378_1_81 :
    Finite.{1} (Fin ec37776_1378_1_41) :=
  @Finite.of_fintype.{0} (Fin ec37776_1378_1_41) (Fin.fintype ec37776_1378_1_41)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_82 :
    Real → Real → Real :=
  ec37776_1378_1_32 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec37776_1378_1_46))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_83 :
    Real → Real → Real :=
  ec37776_1378_1_32 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_84 :
    Real → Real → Real :=
  ec37776_1378_1_29 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec37776_1378_1_46))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_86 :
    Mul.{0} Real :=
  @MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec37776_1378_1_55)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_91 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec37776_1378_1_14))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_92 :
    Real :=
  ec37776_1378_1_11 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_94 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Real → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A ec_h5) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ @OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S ec_h5 (ec37776_1378_1_52 K ec_h0 ec_h1 s U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_95 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (H : Real) ↦ ec37776_1378_1_51 H (ec37776_1378_1_58 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_98 :
    Real → Real → Real :=
  ec37776_1378_1_34 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec37776_1378_1_55)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_100 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S ec_h5 (ec37776_1378_1_52 K ec_h0 ec_h1 s U t) N H

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_101 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Real → Real → Real → Nat → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A ec_h5) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ @OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S ec_h5 (ec37776_1378_1_52 K ec_h0 ec_h1 s U t) N H

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_102 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_68 H (ec37776_1378_1_62 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_104 :
    Real → Real → Real :=
  ec37776_1378_1_29 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec37776_1378_1_50))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_106 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (H : Real) ↦ ec37776_1378_1_29 (@instHMul.{0} Real ec37776_1378_1_45) H (ec37776_1378_1_58 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_107 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec37776_1378_1_50))))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_109 :
    Real → Real → Real :=
  ec37776_1378_1_29 (@instHMul.{0} Real ec37776_1378_1_86)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_111 :
    Real → Real :=
  ec37776_1378_1_82 ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_115 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec37776_1378_1_15)))))) (ec37776_1378_1_62 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_116 :
    Real → Real :=
  ec37776_1378_1_84 ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_120 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_49 K ec_h0 ec_h1 O v (ec37776_1378_1_106 K ec_h0 ec_h1 s q A S H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_121 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_63 (ec37776_1378_1_102 K ec_h0 ec_h1 v H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_122 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (H : Real) ↦ ec37776_1378_1_51 (ec37776_1378_1_106 K ec_h0 ec_h1 s q A S H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_127 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec37776_1378_1_55)))) ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_128 :
    Real :=
  ec37776_1378_1_107 ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_131 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_54 (ec37776_1378_1_100 K ec_h0 ec_h1 s q A ec_h5 S U t H N) (ec37776_1378_1_74 K ec_h0 ec_h1 s q A ec_h5 S t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_135 :
    Real → Real → Real :=
  fun (H : Real) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 H ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_136 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_62 K ec_h0 ec_h1 v) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_137 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_58 K ec_h0 ec_h1 s q A S) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_138 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_139 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_51 (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_131 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_140 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_74 K ec_h0 ec_h1 s q A ec_h5 S t H) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_141 :
    Real → Real :=
  fun (H : Real) ↦ ec37776_1378_1_135 H ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_142 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ ec37776_1378_1_139 K ec_h0 ec_h1 s q A ec_h5 S U t H N

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_145 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_100 K ec_h0 ec_h1 s q A ec_h5 S U t H N) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_146 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_137 K ec_h0 ec_h1 s q A S ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_147 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_136 K ec_h0 ec_h1 v ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_148 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_138 K ec_h0 ec_h1 s q A ec_h5 S ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_149 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_140 K ec_h0 ec_h1 s q A ec_h5 S t H ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_150 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_140 K ec_h0 ec_h1 s q A ec_h5 S t H ec37776_1378_1_73

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_151 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_140 K ec_h0 ec_h1 s q A ec_h5 S t H ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
theorem ec37776_1378_1_152 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1), Finite.{1} (Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (ec37776_1378_1_42 K ec_h0 ec_h1 s)) (Fin ec37776_1378_1_41)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (ec37776_1378_1_42 K ec_h0 ec_h1 s)) (Fin ec37776_1378_1_41) (@Finite.instSum.{0, 0} (Fin (ec37776_1378_1_42 K ec_h0 ec_h1 s)) (Fin ec37776_1378_1_41) (@Finite.of_fintype.{0} (Fin (ec37776_1378_1_42 K ec_h0 ec_h1 s)) (Fin.fintype (ec37776_1378_1_42 K ec_h0 ec_h1 s))) ec37776_1378_1_81) ec37776_1378_1_81

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_154 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_109 (ec37776_1378_1_131 K ec_h0 ec_h1 s q A ec_h5 S U t H N) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_155 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_115 K ec_h0 ec_h1 v) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_156 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_145 K ec_h0 ec_h1 s q A ec_h5 S U t H N ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_158 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_145 K ec_h0 ec_h1 s q A ec_h5 S U t H N ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_159 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_155 K ec_h0 ec_h1 v ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_160 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_155 K ec_h0 ec_h1 v ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_161 :
    Real → Real :=
  fun (H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_141 H) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_163 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_158 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_164 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_82 (ec37776_1378_1_147 K ec_h0 ec_h1 v) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_165 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_82 (ec37776_1378_1_146 K ec_h0 ec_h1 s q A S) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_166 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_82 (ec37776_1378_1_148 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_167 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_149 K ec_h0 ec_h1 s q A ec_h5 S t H) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_168 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_151 K ec_h0 ec_h1 s q A ec_h5 S t H) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_169 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_163 K ec_h0 ec_h1 s q A ec_h5 S U t H N ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_170 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_82 (ec37776_1378_1_160 K ec_h0 ec_h1 v) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_171 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (H : Real) ↦ ec37776_1378_1_135 H (ec37776_1378_1_146 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
theorem ec37776_1378_1_172 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Nonempty.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @Pi.instNonempty.{1, 1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)) fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) ↦ @Pi.instNonempty.{1, 1} Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_174 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_138 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_149 K ec_h0 ec_h1 s q A ec_h5 S t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_175 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_138 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_150 K ec_h0 ec_h1 s q A ec_h5 S t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_176 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_138 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_156 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_177 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_135 H (ec37776_1378_1_160 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_178 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_138 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_158 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_179 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_174 K ec_h0 ec_h1 s q A ec_h5 S t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_180 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_171 K ec_h0 ec_h1 s q A S H) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_182 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_178 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_183 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t H : Real) ↦ ec37776_1378_1_179 K ec_h0 ec_h1 s q A ec_h5 S t H ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_186 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_177 K ec_h0 ec_h1 v H) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_188 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_182 K ec_h0 ec_h1 s q A ec_h5 S U t H N ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
theorem ec37776_1378_1_190 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (A : Type) (ec_h5 : Fintype.{0} A), Finite.{1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (A : Type) (ec_h5 : Fintype.{0} A) ↦ @Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A ec_h5) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_1378_1_42 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_1378_1_42 K ec_h0 ec_h1 s)) (ec37776_1378_1_152 K ec_h0 ec_h1 s) (ec37776_1378_1_152 K ec_h0 ec_h1 s))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_192 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_163 K ec_h0 ec_h1 s q A ec_h5 S U t H N (ec37776_1378_1_167 K ec_h0 ec_h1 s q A ec_h5 S t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_194 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) (ec37776_1378_1_190 K ec_h0 ec_h1 s A ec_h5)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_198 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Add.{0} (Multiset.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @Multiset.instAdd.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_201 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_182 K ec_h0 ec_h1 s q A ec_h5 S U t H N (ec37776_1378_1_183 K ec_h0 ec_h1 s q A ec_h5 S t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
theorem ec37776_1378_1_202 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Finite.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @Pi.finite.{1, 1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)) (ec37776_1378_1_190 K ec_h0 ec_h1 s A ec_h5) fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) ↦ @Pi.finite.{1, 1} Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype.{0} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S) a))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_203 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @AddMonoidHom.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@AddCancelCommMonoid.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@Multiset.instAddCancelCommMonoid.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real)))))) (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test.fee K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_202 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_206 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_1378_1_22 K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 O) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_202 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_172 K ec_h0 ec_h1 s q A S) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_207 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ @ec37776_1378_1_22 K ec_h0 (ec37776_1378_1_49 K ec_h0 ec_h1 O v (ec37776_1378_1_95 K ec_h0 ec_h1 s q A S H)) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_202 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_172 K ec_h0 ec_h1 s q A S) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_208 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ @ec37776_1378_1_22 K ec_h0 (ec37776_1378_1_120 K ec_h0 ec_h1 O s q A S v H) (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_202 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_172 K ec_h0 ec_h1 s q A S) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_213 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@instHAdd.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (ec37776_1378_1_198 K ec_h0 ec_h1 s q A ec_h5 S))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_214 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → AddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@AddCancelCommMonoid.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (@Multiset.instAddCancelCommMonoid.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real)))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_215 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Real → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_213 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_65 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_94 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_216 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Real → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_213 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_69 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_94 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_217 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → FunLike.{1, 1, 1} (@AddMonoidHom.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real (ec37776_1378_1_214 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_44) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @AddMonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real (ec37776_1378_1_214 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_44

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_218 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @ec37776_1378_1_22 K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_202 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_172 K ec_h0 ec_h1 s q A S) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_215 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_219 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_206 K ec_h0 ec_h1 O s q A ec_h5 S (ec37776_1378_1_215 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_220 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) ↦ ec37776_1378_1_207 K ec_h0 ec_h1 O s q A ec_h5 S v H (ec37776_1378_1_215 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_221 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_68 (ec37776_1378_1_219 K ec_h0 ec_h1 O s q A ec_h5 S U t) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_222 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) ↦ ec37776_1378_1_208 K ec_h0 ec_h1 O s q A ec_h5 S v H (ec37776_1378_1_215 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_223 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_219 K ec_h0 ec_h1 O s q A ec_h5 S U t) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_224 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_223 K ec_h0 ec_h1 O s q A ec_h5 S U t ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_225 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_223 K ec_h0 ec_h1 O s q A ec_h5 S U t ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_226 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_220 K ec_h0 ec_h1 O s q A ec_h5 S v U t H) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_227 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_221 K ec_h0 ec_h1 O s q A ec_h5 S U t) (ec37776_1378_1_131 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_228 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) ↦ ec37776_1378_1_226 K ec_h0 ec_h1 O s q A ec_h5 S v U t H ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_229 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) ↦ ec37776_1378_1_226 K ec_h0 ec_h1 O s q A ec_h5 S v U t H ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_230 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_219 K ec_h0 ec_h1 O s q A ec_h5 S U t) (ec37776_1378_1_154 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_232 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_220 K ec_h0 ec_h1 O s q A ec_h5 S v U t H) (ec37776_1378_1_139 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_233 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_224 K ec_h0 ec_h1 O s q A ec_h5 S U t) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_234 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_225 K ec_h0 ec_h1 O s q A ec_h5 S U t) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_235 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_230 K ec_h0 ec_h1 O s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_237 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_229 K ec_h0 ec_h1 O s q A ec_h5 S v U t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_238 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_109 (ec37776_1378_1_227 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_239 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) ↦ ec37776_1378_1_237 K ec_h0 ec_h1 O s q A ec_h5 S v U t H ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_240 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_109 (ec37776_1378_1_221 K ec_h0 ec_h1 O s q A ec_h5 S U t) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S)) (ec37776_1378_1_154 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_241 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_175 K ec_h0 ec_h1 s q A ec_h5 S t H) (ec37776_1378_1_233 K ec_h0 ec_h1 O s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_242 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) ↦ ec37776_1378_1_179 K ec_h0 ec_h1 s q A ec_h5 S t H (ec37776_1378_1_234 K ec_h0 ec_h1 O s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_243 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_176 K ec_h0 ec_h1 s q A ec_h5 S U t H N) (ec37776_1378_1_241 K ec_h0 ec_h1 O s q A ec_h5 S U t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_244 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_182 K ec_h0 ec_h1 s q A ec_h5 S U t H N (ec37776_1378_1_242 K ec_h0 ec_h1 O s q A ec_h5 S U t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_246 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_237 K ec_h0 ec_h1 O s q A ec_h5 S v U t H (ec37776_1378_1_201 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_247 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Real → Real → Real → Nat → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_213 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_216 K ec_h0 ec_h1 s q A ec_h5 S U t) (ec37776_1378_1_101 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_249 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_206 K ec_h0 ec_h1 O s q A ec_h5 S (ec37776_1378_1_247 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_250 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_207 K ec_h0 ec_h1 O s q A ec_h5 S v H (ec37776_1378_1_247 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_251 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_208 K ec_h0 ec_h1 O s q A ec_h5 S v H (ec37776_1378_1_247 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_252 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_249 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_253 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_252 K ec_h0 ec_h1 O s q A ec_h5 S U t H N ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_254 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_252 K ec_h0 ec_h1 O s q A ec_h5 S U t H N ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_255 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_251 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_256 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_254 K ec_h0 ec_h1 O s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_257 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_255 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N ec37776_1378_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_258 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_255 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_260 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_256 K ec_h0 ec_h1 O s q A ec_h5 S U t H N ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_261 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_257 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_262 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_258 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_263 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (ec_h5 : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @DFunLike.coe.{1, 1, 1} (@AddMonoidHom.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) Real (ec37776_1378_1_214 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_44) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) (ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S)) ↦ Real) (ec37776_1378_1_217 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_203 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_264 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_263 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_69 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_266 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_56 (ec37776_1378_1_264 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_267 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_263 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_94 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_268 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_263 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_101 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_269 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_266 K ec_h0 ec_h1 s q A ec_h5 S ec37776_1378_1_48

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_270 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_51 (ec37776_1378_1_58 K ec_h0 ec_h1 s q A S) (ec37776_1378_1_264 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_271 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_68 (ec37776_1378_1_264 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_62 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_272 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_68 (ec37776_1378_1_270 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_273 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_84 (ec37776_1378_1_91 (ec37776_1378_1_264 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_76)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_274 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_121 K ec_h0 ec_h1 v H (ec37776_1378_1_270 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_275 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_122 K ec_h0 ec_h1 s q A S H (ec37776_1378_1_271 K ec_h0 ec_h1 s q A ec_h5 S v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_276 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_273 K ec_h0 ec_h1 s q A ec_h5 S ec37776_1378_1_77

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_277 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_51 (ec37776_1378_1_102 K ec_h0 ec_h1 v H) (ec37776_1378_1_272 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_278 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_121 K ec_h0 ec_h1 v H (ec37776_1378_1_63 (ec37776_1378_1_272 K ec_h0 ec_h1 s q A ec_h5 S) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_279 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_82 (ec37776_1378_1_276 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_280 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_109 (ec37776_1378_1_277 K ec_h0 ec_h1 s q A ec_h5 S v H) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_281 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_137 K ec_h0 ec_h1 s q A S (ec37776_1378_1_276 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_283 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_273 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_159 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_284 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_273 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_160 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_285 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_82 (ec37776_1378_1_281 K ec_h0 ec_h1 s q A ec_h5 S) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_287 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_82 (ec37776_1378_1_284 K ec_h0 ec_h1 s q A ec_h5 S v) ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_289 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_137 K ec_h0 ec_h1 s q A S (ec37776_1378_1_283 K ec_h0 ec_h1 s q A ec_h5 S v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_290 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_1378_1_137 K ec_h0 ec_h1 s q A S (ec37776_1378_1_284 K ec_h0 ec_h1 s q A ec_h5 S v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_291 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_135 H (ec37776_1378_1_289 K ec_h0 ec_h1 s q A ec_h5 S v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_292 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_135 H (ec37776_1378_1_290 K ec_h0 ec_h1 s q A ec_h5 S v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_293 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_82 (ec37776_1378_1_292 K ec_h0 ec_h1 s q A ec_h5 S v H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_294 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (H : Real) ↦ ec37776_1378_1_293 K ec_h0 ec_h1 s q A ec_h5 S v H ec37776_1378_1_79

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_296 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_228 K ec_h0 ec_h1 O s q A ec_h5 S v U t H) (ec37776_1378_1_243 K ec_h0 ec_h1 O s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_297 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_237 K ec_h0 ec_h1 O s q A ec_h5 S v U t H (ec37776_1378_1_244 K ec_h0 ec_h1 O s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_299 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_263 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_216 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_300 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_56 (ec37776_1378_1_299 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_301 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_256 K ec_h0 ec_h1 O s q A ec_h5 S U t H N (ec37776_1378_1_239 K ec_h0 ec_h1 O s q A ec_h5 S v U t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_302 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_235 K ec_h0 ec_h1 O s q A ec_h5 S U t H N (ec37776_1378_1_274 K ec_h0 ec_h1 s q A ec_h5 S v H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_303 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_227 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_277 K ec_h0 ec_h1 s q A ec_h5 S v H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_304 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_275 K ec_h0 ec_h1 s q A ec_h5 S v H) (ec37776_1378_1_232 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_305 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_109 (ec37776_1378_1_303 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) (ec37776_1378_1_67 K ec_h0 ec_h1 s q A ec_h5 S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_306 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_238 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_280 K ec_h0 ec_h1 s q A ec_h5 S v H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_307 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_54 (ec37776_1378_1_249 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_251 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_308 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_263 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_247 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_309 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_256 K ec_h0 ec_h1 O s q A ec_h5 S U t H N (ec37776_1378_1_261 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_310 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_293 K ec_h0 ec_h1 s q A ec_h5 S v H (ec37776_1378_1_244 K ec_h0 ec_h1 O s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_311 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_293 K ec_h0 ec_h1 s q A ec_h5 S v H (ec37776_1378_1_246 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_312 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_1378_1_266 K ec_h0 ec_h1 s q A ec_h5 S (ec37776_1378_1_267 K ec_h0 ec_h1 s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_313 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_304 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) (ec37776_1378_1_219 K ec_h0 ec_h1 O s q A ec_h5 S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_314 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_82 (ec37776_1378_1_291 K ec_h0 ec_h1 s q A ec_h5 S v H) (ec37776_1378_1_296 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_315 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_293 K ec_h0 ec_h1 s q A ec_h5 S v H (ec37776_1378_1_297 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_316 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_300 K ec_h0 ec_h1 s q A ec_h5 S U t (ec37776_1378_1_268 K ec_h0 ec_h1 s q A ec_h5 S U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_317 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_307 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) (ec37776_1378_1_250 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_319 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_83 (ec37776_1378_1_249 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_313 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_320 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_56 (ec37776_1378_1_317 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) (ec37776_1378_1_222 K ec_h0 ec_h1 O s q A ec_h5 S v U t H)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_321 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_256 K ec_h0 ec_h1 O s q A ec_h5 S U t H N (ec37776_1378_1_315 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_408 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_83 (ec37776_1378_1_302 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) (ec37776_1378_1_320 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_441 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_1378_1_42 K ec_h0 ec_h1 s))) (ec37776_1378_1_61 K ec_h0 ec_h1 s q A S)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_1378_1_194 K ec_h0 ec_h1 s q A ec_h5 S

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
@[reducible] noncomputable def ec37776_1378_1_490 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real → Real → Nat → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (U t H : Real) (N : Nat) ↦ ec37776_1378_1_30 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec37776_1378_1_319 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N) (ec37776_1378_1_408 K ec_h0 ec_h1 O s q A ec_h5 S v U t H N)

end Taper

open Taper

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_0 :
    Pow.{0, 0} Nat Nat → HPow.{0, 0, 0} Nat Nat Nat :=
  @instHPow.{0, 0} Nat Nat

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_2 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) {q : Nat} (self : @OAI.NumberTheory.Beal.Leaf K ec_h0 q), Nonempty.{1} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q self) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_4 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_5 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.zero

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_7 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → (P : @OAI.NumberTheory.Beal.Packet K ec_h0 q A) → Finite.{1} A → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A P) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.Packet.env K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_8 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → @OAI.NumberTheory.Beal.Stage K ec_h0 q → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.Stage.δ K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_12 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_13 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_14 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → (self : @OAI.NumberTheory.Beal.Leaf K ec_h0 q) → Fintype.{0} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q self) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.Leaf.fin K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_16 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_19 :
    OAI.NumberTheory.Beal.Rate.Ladder.U :=
  OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 9999999999999))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_21 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_23 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.Place.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Transcendence.Arith.FinPlace.place.{0} K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_28 :
    (K : Type) → (ec_h0 : Field.{0} K) → CommRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @NumberField.instCommRingRingOfIntegers.{0} K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_29 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → A → @OAI.NumberTheory.Beal.Leaf K ec_h0 q :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.Packet.leaf K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_30 :
    Int → Int :=
  @Neg.neg.{0} Int Int.instNegInt

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_32 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → @OAI.NumberTheory.Beal.Stage K ec_h0 q :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.Packet.stage K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_36 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_37 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → OAI.NumberTheory.Beal.Angle :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.Packet.angle K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_40 :
    OAI.NumberTheory.Beal.Rate.Ladder.U :=
  OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1000000))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_41 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_42 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_43 :
    OAI.NumberTheory.Beal.Rate.Ladder.U :=
  OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000000))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_45 :
    OAI.NumberTheory.Beal.Rate.Ladder.U :=
  OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 200000000000))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_47 :
    OAI.NumberTheory.Beal.Rate.Ladder.U :=
  OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999999))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_48 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero OAI.NumberTheory.Beal.Rate.Ladder.U.any

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_49 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → NatCast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @AddMonoidWithOne.toNatCast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_50 :
    OAI.NumberTheory.Beal.Rate.Ladder.U → OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999999999999)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_53 :
    OAI.NumberTheory.Beal.Rate.Ladder.U → OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999999)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_54 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_55 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.Place.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.weight.{0} K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_56 :
    (K : Type) → (ec_h0 : Field.{0} K) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → Semigroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @SemigroupWithZero.toSemigroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_57 :
    OAI.NumberTheory.Beal.Rate.Ladder.U → OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 200000000000)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_59 :
    HSub.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_60 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_61 :
    OAI.NumberTheory.Beal.Rate.Ladder.U → OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 99999999999)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_62 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_63 :
    (K : Type) → (ec_h0 : Field.{0} K) → NonUnitalSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @NonUnitalSemiring.toSemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_64 :
    HPow.{0, 0, 0} Nat Nat Nat → Nat → Nat → Nat :=
  @HPow.hPow.{0, 0, 0} Nat Nat Nat

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_65 :
    OAI.NumberTheory.Beal.Rate.Ladder.U → OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 10000000000000)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_66 :
    Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  ec37776_2402_1_13 Real.instNatCast

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_67 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_68 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → {X : Type} → {A : OAI.NumberTheory.Beal.Cone.Env X} → Finite.{1} X → @AddMonoidHom.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) Real (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test.fee K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_69 :
    (K : Type) → (ec_h0 : Field.{0} K) → NatCast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Nat.cast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_70 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec37776_2402_1_21

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_72 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 500000) (@instOfNat (nat_lit 500000))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_73 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_74 :
    @Algebra.{0, 0} NNRat Real instCommSemiringNNRat Real.semiring → @Module.{0, 0} NNRat Real (@CommSemiring.toSemiring.{0} NNRat instCommSemiringNNRat) (@Semiring.toAddCommMonoid.{0} Real Real.semiring) :=
  @Algebra.toModule.{0, 0} NNRat Real instCommSemiringNNRat Real.semiring

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_75 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {A : Type} (inst : Fintype.{0} A), Finite.{1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.Taper.q852aux_3 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_76 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 12000) (@instOfNat (nat_lit 12000))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_78 :
    AddZero.{0} Real :=
  @AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_79 :
    (@Subtype.{1} Nat fun (p : Nat) ↦ Nat.Prime p) → Nat :=
  @Subtype.val.{1} Nat fun (p : Nat) ↦ Nat.Prime p

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_81 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero ec37776_2402_1_43

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_82 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → Nat → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_83 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec37776_2402_1_16

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_84 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_85 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_86 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 12000000001)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_87 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {q : Nat} {A : Type} (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Nonempty.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.Taper.q852aux_2 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_88 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_89 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_90 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_91 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_92 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.κ K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_93 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any ec37776_2402_1_43

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_94 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.any ec37776_2402_1_40

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_95 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_96 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Fintype.{0} A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_97 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_98 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk OAI.NumberTheory.Beal.Rate.Ladder.U.zero (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 9499999999999)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_99 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → OAI.NumberTheory.Beal.Band :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Spectral.Input.band K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_100 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_102 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_103 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_104 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_105 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10000000) (instOfNatNat (nat_lit 10000000))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_106 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {q : Nat} {A : Type} (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Finite.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.Taper.q852aux_1 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_107 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.State.marks K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_108 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_109 :
    Real :=
  ec37776_2402_1_12 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_110 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ OAI.NumberTheory.Beal.Band.len (ec37776_2402_1_99 K ec_h0 ec_h1 s)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_111 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_112 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  ec37776_2402_1_50 (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999999999999998)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_113 :
    Real → Real → Real :=
  ec37776_2402_1_59 (@instHSub.{0} Real Real.instSub)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_114 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 12000000000))) ec37776_2402_1_43

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_115 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K ec_h0))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_117 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.negSucc (nat_lit 999499999999999))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.negSucc (nat_lit 999499999999998)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_118 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 0))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 1)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_119 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  ec37776_2402_1_50 ec37776_2402_1_47

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_120 :
    Real → Real → Real :=
  ec37776_2402_1_60 (@instHMul.{0} Real Real.instMul)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_121 :
    @CharZero.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec37776_2402_1_70)))) → @Algebra.{0, 0} NNRat Real instCommSemiringNNRat (@DivisionSemiring.toSemiring.{0} Real ec37776_2402_1_70) :=
  @DivisionSemiring.toNNRatAlgebra.{0} Real ec37776_2402_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_122 :
    Real → Real → Real :=
  ec37776_2402_1_54 (@instHAdd.{0} Real Real.instAdd)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_123 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  ec37776_2402_1_65 (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 10000000000000)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_124 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 500000000000))) (OAI.NumberTheory.Beal.Rate.Ladder.U.pos (Int.ofNat (nat_lit 500000000000)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_125 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec37776_2402_1_70

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_126 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  OAI.NumberTheory.Beal.Rate.Ladder.Box.mk (OAI.NumberTheory.Beal.Rate.Ladder.U.neg (Int.ofNat (nat_lit 1000000))) ec37776_2402_1_40

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_127 :
    (K : Type) → (ec_h0 : Field.{0} K) → Ring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec37776_2402_1_28 K ec_h0)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_128 :
    OAI.NumberTheory.Beal.Rate.Ladder.Box :=
  ec37776_2402_1_57 ec37776_2402_1_45

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_129 :
    Int → Real :=
  @Int.rawCast.{0} Real ec37776_2402_1_108

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_130 :
    Int :=
  ec37776_2402_1_30 ec37776_2402_1_73

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_131 :
    Real :=
  ec37776_2402_1_4 (ec37776_2402_1_66 OAI.NumberTheory.Beal.Calibration.Taper.top₁.q852aux_1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_132 :
    Real :=
  ec37776_2402_1_4 (ec37776_2402_1_66 OAI.NumberTheory.Beal.Calibration.Taper.q852aux_4)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_133 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (ec37776_2402_1_85 K ec_h0 ec_h1 s) → OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.Calibration.Act.h K ec_h0 (ec37776_2402_1_85 K ec_h0 ec_h1 s)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_134 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 O)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_135 :
    Int :=
  ec37776_2402_1_30 (@OfNat.ofNat.{0} Int (nat_lit 10000) (@instOfNat (nat_lit 10000)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_136 :
    Int :=
  ec37776_2402_1_30 (@OfNat.ofNat.{0} Int (nat_lit 10000000) (@instOfNat (nat_lit 10000000)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_140 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Taper.waste.q852aux_1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_141 :
    Real :=
  ec37776_2402_1_4 (ec37776_2402_1_66 OAI.NumberTheory.Beal.Calibration.Taper.gain.q852aux_1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_142 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne.{0} Real ec37776_2402_1_108

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_143 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec37776_2402_1_16))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_144 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec37776_2402_1_125

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_146 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_147 :
    Real :=
  ec37776_2402_1_129 (Int.negOfNat (nat_lit 1))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_149 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec37776_2402_1_142

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_150 :
    Real :=
  ec37776_2402_1_129 (Int.negOfNat (nat_lit 2))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_153 :
    Real :=
  ec37776_2402_1_149 (nat_lit 2)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_154 :
    Real :=
  ec37776_2402_1_149 (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_156 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec37776_2402_1_143

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_157 :
    (K : Type) → (ec_h0 : Field.{0} K) → Semiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Ring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec37776_2402_1_127 K ec_h0)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_159 :
    Nat → Nat → Nat :=
  ec37776_2402_1_64 (ec37776_2402_1_0 (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_161 :
    Real :=
  ec37776_2402_1_156 (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_162 :
    Real :=
  ec37776_2402_1_12 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec37776_2402_1_16)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_163 :
    Real :=
  @Nat.rawCast.{0} Real ec37776_2402_1_144 (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_164 :
    Real :=
  ec37776_2402_1_156 (nat_lit 2)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_165 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_166 :
    @Module.{0, 0} NNRat Real (@CommSemiring.toSemiring.{0} NNRat instCommSemiringNNRat) (@Semiring.toAddCommMonoid.{0} Real Real.semiring) :=
  ec37776_2402_1_74 (ec37776_2402_1_121 OAI.NumberTheory.Beal.Calibration.Taper.q852aux_5)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_167 :
    Finite.{1} (Fin ec37776_2402_1_100) :=
  @Finite.of_fintype.{0} (Fin ec37776_2402_1_100) (Fin.fintype ec37776_2402_1_100)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_168 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @Sum.inl.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_169 :
    Real → Real → Real :=
  ec37776_2402_1_60 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec37776_2402_1_83))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_170 :
    Real → Real → Real :=
  ec37776_2402_1_54 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_171 :
    Real → Real → Real :=
  ec37776_2402_1_54 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec37776_2402_1_83))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_172 :
    Filter.{0} OAI.NumberTheory.Beal.Rate :=
  @Filter.atTop.{0} OAI.NumberTheory.Beal.Rate (@PartialOrder.toPreorder.{0} OAI.NumberTheory.Beal.Rate (@SemilatticeInf.toPartialOrder.{0} OAI.NumberTheory.Beal.Rate (@Lattice.toSemilatticeInf.{0} OAI.NumberTheory.Beal.Rate (@DistribLattice.toLattice.{0} OAI.NumberTheory.Beal.Rate (@instDistribLatticeOfLinearOrder.{0} OAI.NumberTheory.Beal.Rate OAI.NumberTheory.Beal.Rate.instLinearOrder)))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_180 :
    Real :=
  ec37776_2402_1_12 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_181 :
    Real → Nat → Real :=
  ec37776_2402_1_62 (ec37776_2402_1_42 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec37776_2402_1_16))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_182 :
    Real → Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec37776_2402_1_21))))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_187 :
    Real → Real → Real :=
  ec37776_2402_1_60 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec37776_2402_1_108))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_188 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec37776_2402_1_108))))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_191 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_69 K ec_h0 (ec37776_2402_1_49 K ec_h0 (@AddGroupWithOne.toAddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddGroupWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec37776_2402_1_127 K ec_h0))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_194 :
    Real → Real :=
  ec37776_2402_1_169 ec37776_2402_1_164

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_195 :
    Real → Real :=
  ec37776_2402_1_171 ec37776_2402_1_164

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_200 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec37776_2402_1_70))))) ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_201 :
    Real :=
  ec37776_2402_1_188 ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_202 :
    Real :=
  ec37776_2402_1_188 ec37776_2402_1_150

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_203 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_69 K ec_h0 (ec37776_2402_1_49 K ec_h0 (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Semiring.toNonAssocSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec37776_2402_1_157 K ec_h0)))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_205 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @Module.finrank.{0, 0} Rat K Rat.semiring (@Semiring.toAddCommMonoid.{0} K (ec37776_2402_1_115 K ec_h0)) (@Algebra.toModule.{0, 0} Rat K Rat.commSemiring (ec37776_2402_1_115 K ec_h0) (@DivisionRing.toRatAlgebra.{0} K (@Field.toDivisionRing.{0} K ec_h0) (@NumberField.to_charZero.{0} K ec_h0 ec_h1)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_207 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ OAI.NumberTheory.Beal.Rate.Ladder.Fits.cast (ec37776_2402_1_205 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_209 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_36 (ec37776_2402_1_205 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_210 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @HPow.hPow.{0, 0, 0} (@NumberField.RingOfIntegers.{0} K ec_h0) Nat (@NumberField.RingOfIntegers.{0} K ec_h0) (@instHPow.{0, 0} (@NumberField.RingOfIntegers.{0} K ec_h0) Nat (@NPow.toPow.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Monoid.toNPow.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Semiring.toMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec37776_2402_1_28 K ec_h0)))))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_211 :
    Real :=
  ec37776_2402_1_195 ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_217 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_110 K ec_h0 ec_h1 s) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_218 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_120 ec37776_2402_1_141 (ec37776_2402_1_209 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_219 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_120 ec37776_2402_1_132 (ec37776_2402_1_209 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_221 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_217 K ec_h0 ec_h1 s ec37776_2402_1_164

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_222 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_217 K ec_h0 ec_h1 s ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_224 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_120 (ec37776_2402_1_219 K ec_h0 ec_h1) (ec37776_2402_1_110 K ec_h0 ec_h1 s)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_225 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_120 (ec37776_2402_1_218 K ec_h0 ec_h1) (ec37776_2402_1_110 K ec_h0 ec_h1 s)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_226 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1), Finite.{1} (Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (Fin ec37776_2402_1_100)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (Fin ec37776_2402_1_100) (@Finite.instSum.{0, 0} (Fin (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (Fin ec37776_2402_1_100) (@Finite.of_fintype.{0} (Fin (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (Fin.fintype (ec37776_2402_1_85 K ec_h0 ec_h1 s))) ec37776_2402_1_167) ec37776_2402_1_167

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_227 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_209 K ec_h0 ec_h1) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_228 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_171 (ec37776_2402_1_222 K ec_h0 ec_h1 s) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_229 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_227 K ec_h0 ec_h1 ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_230 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_227 K ec_h0 ec_h1 ec37776_2402_1_164

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_231 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_171 (ec37776_2402_1_230 K ec_h0 ec_h1) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_232 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_171 (ec37776_2402_1_229 K ec_h0 ec_h1) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_234 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_227 K ec_h0 ec_h1 (ec37776_2402_1_221 K ec_h0 ec_h1 s)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_239 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1), Finite.{1} (Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (ec37776_2402_1_226 K ec_h0 ec_h1 s) (ec37776_2402_1_226 K ec_h0 ec_h1 s)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_246 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_171 (ec37776_2402_1_234 K ec_h0 ec_h1 s) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_253 :
    (K : Type) → (ec_h0 : Field.{0} K) → NonUnitalSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_63 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_254 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → A → @OAI.NumberTheory.Beal.Leaf K ec_h0 q :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_29 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_255 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → OAI.NumberTheory.Beal.Angle :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_37 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_256 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_191 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_257 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → (self : @OAI.NumberTheory.Beal.Leaf K ec_h0 q) → Fintype.{0} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q self) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_14 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_258 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_210 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_259 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → (P : @OAI.NumberTheory.Beal.Packet K ec_h0 q A) → Finite.{1} A → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A P) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_7 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_260 :
    (K : Type) → (ec_h0 : Field.{0} K) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → Semigroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_56 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_261 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → @OAI.NumberTheory.Beal.Stage K ec_h0 q → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_8 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_262 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) {q : Nat} (self : @OAI.NumberTheory.Beal.Leaf K ec_h0 q), Nonempty.{1} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q self) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_2 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_263 :
    (K : Type) → (ec_h0 : Field.{0} K) → Semiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_157 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_264 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_203 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_265 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → @OAI.NumberTheory.Beal.Stage K ec_h0 q :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_32 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_266 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_227 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_268 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → {X : Type} → {A : OAI.NumberTheory.Beal.Cone.Env X} → Finite.{1} X → @AddMonoidHom.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) Real (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @ec37776_2402_1_68 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_269 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_205 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_271 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_209 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_272 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.Place.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_23 K ec_h0 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_273 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_207 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_274 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_232 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_276 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_231 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_277 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_92 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_278 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_224 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_279 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_67 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_281 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_104 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_282 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_95 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_283 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {q : Nat} {A : Type} (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Nonempty.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_87 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_285 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_97 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_286 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Fintype.{0} A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_96 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_287 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_89 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_288 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (ec37776_2402_1_85 K ec_h0 ec_h1 s) → OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_133 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_289 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_225 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_290 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_246 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_291 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_168 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_293 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_217 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_294 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_88 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_295 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_110 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_296 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_228 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_297 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {q : Nat} {A : Type} (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Finite.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_106 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_298 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_91 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_299 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → Nat → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_82 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_300 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @ec37776_2402_1_134 K ec_h0 ec_h1 O

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_302 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → OAI.NumberTheory.Beal.Band :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_99 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_303 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {A : Type} (inst : Fintype.{0} A), Finite.{1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_75 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_304 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_103 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_305 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_85 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_306 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_107 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_307 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1), Finite.{1} (Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_239 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_308 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_234 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_310 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_79 (ec37776_2402_1_279 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_311 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_55 K ec_h0 ec_h1 (ec37776_2402_1_272 K ec_h0 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_312 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_182 (ec37776_2402_1_311 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_313 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_311 K ec_h0 ec_h1 v) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_314 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_312 K ec_h0 ec_h1 v) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_315 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_313 K ec_h0 ec_h1 v ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_316 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_314 K ec_h0 ec_h1 v ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_317 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_171 (ec37776_2402_1_315 K ec_h0 ec_h1 v) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_318 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_171 (ec37776_2402_1_316 K ec_h0 ec_h1 v) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_319 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → (P : @OAI.NumberTheory.Beal.Packet K ec_h0 q A) → Finite.{1} A → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A P) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_259 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_320 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → @OAI.NumberTheory.Beal.Stage K ec_h0 q :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_265 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_321 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) {q : Nat} (self : @OAI.NumberTheory.Beal.Leaf K ec_h0 q), Nonempty.{1} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q self) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_262 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_322 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → @OAI.NumberTheory.Beal.Stage K ec_h0 q → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_261 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_323 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_256 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_324 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_258 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_325 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → (self : @OAI.NumberTheory.Beal.Leaf K ec_h0 q) → Fintype.{0} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q self) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_257 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_326 :
    (K : Type) → (ec_h0 : Field.{0} K) → NonUnitalSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_253 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_327 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → A → @OAI.NumberTheory.Beal.Leaf K ec_h0 q :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_254 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_328 :
    (K : Type) → (ec_h0 : Field.{0} K) → Semiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_263 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_329 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_264 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_330 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Packet K ec_h0 q A → OAI.NumberTheory.Beal.Angle :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_255 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_331 :
    (K : Type) → (ec_h0 : Field.{0} K) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → Semigroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_260 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_333 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_276 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_334 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → {X : Type} → {A : OAI.NumberTheory.Beal.Cone.Env X} → Finite.{1} X → @AddMonoidHom.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) Real (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @ec37776_2402_1_268 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_335 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_269 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_337 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_266 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_338 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_271 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_339 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_273 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_341 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_274 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_344 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_311 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_345 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → OAI.NumberTheory.Beal.Band :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_302 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_346 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_295 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_347 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_310 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_348 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_287 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_349 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Fintype.{0} A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_286 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_350 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_294 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_352 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_282 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_353 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_305 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_354 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (ec37776_2402_1_85 K ec_h0 ec_h1 s) → OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_288 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_355 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {q : Nat} {A : Type} (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Nonempty.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_283 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_356 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_312 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_357 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → Nat → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_299 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_358 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_318 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_361 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @ec37776_2402_1_300 K ec_h0 ec_h1 O

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_362 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_306 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_363 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_281 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_364 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_290 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_365 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_293 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_366 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1), Finite.{1} (Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_307 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_367 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_277 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_368 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_298 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_369 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {q : Nat} {A : Type} (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Finite.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_297 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_370 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_291 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_371 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_315 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_372 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) {A : Type} (inst : Fintype.{0} A), Finite.{1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_303 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_373 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_278 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_374 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_289 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_375 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_296 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_376 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_316 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_377 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_285 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_378 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_304 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_379 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_314 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_380 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_317 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_381 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_308 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_383 :
    (A : Type) → Fintype.{0} A → Finset.{0} A :=
  fun (A : Type) (inst : Fintype.{0} A) ↦ @Finset.univ.{0} A inst

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_385 :
    (K : Type) → (ec_h0 : Field.{0} K) → NonUnitalSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_326 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_386 :
    Nat → Nat :=
  fun (D : Nat) ↦ ec37776_2402_1_159 D ec37776_2402_1_100

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_387 :
    OAI.NumberTheory.Beal.Rate → Nat :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.n g ec37776_2402_1_102

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_388 :
    (K : Type) → (ec_h0 : Field.{0} K) → SemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) → Semigroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_331 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_389 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_323 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_390 :
    OAI.NumberTheory.Beal.Rate → Nat :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.n g ec37776_2402_1_105

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_392 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.r g ec37776_2402_1_135

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_393 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.r g ec37776_2402_1_72

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_394 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.r g ec37776_2402_1_76

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_395 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_329 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_397 :
    (K : Type) → (ec_h0 : Field.{0} K) → Semiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_328 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_398 :
    OAI.NumberTheory.Beal.Rate → Real → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_146 (ec37776_2402_1_393 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_399 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_339 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_400 :
    (A : Type) → @Module.{0, 0} NNRat Real (@CommSemiring.toSemiring.{0} NNRat instCommSemiringNNRat) Real.instAddCommMonoid → Finset.{0} A → (A → Real) → Real :=
  fun (A : Type) ↦ @Finset.expect.{0, 0} A Real Real.instAddCommMonoid

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_402 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_333 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_404 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_335 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_405 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_337 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_406 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_338 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_407 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec37776_2402_1_341 K ec_h0 ec_h1

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_408 :
    Real → Real → Real :=
  fun (t : Real) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 t ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_410 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_364 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_411 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_347 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_412 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_370 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_413 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_373 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_414 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_374 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_415 :
    Real → Real :=
  fun (t : Real) ↦ ec37776_2402_1_408 t ec37776_2402_1_150

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_417 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_380 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_418 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_375 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_419 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_381 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_420 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_371 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_422 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_376 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_423 :
    Real → Real :=
  fun (t : Real) ↦ ec37776_2402_1_408 t ec37776_2402_1_153

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_425 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_358 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_426 :
    Real → Real :=
  fun (t : Real) ↦ ec37776_2402_1_408 t ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_427 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_344 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_428 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_353 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_429 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_365 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_430 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_346 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_434 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_356 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_435 :
    Real → Real :=
  fun (t : Real) ↦ ec37776_2402_1_408 t ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_436 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_379 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_437 :
    OAI.NumberTheory.Beal.Rate → Real → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_393 g) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_438 :
    OAI.NumberTheory.Beal.Rate → Nat → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) (q : Nat) ↦ ec37776_2402_1_398 g (ec37776_2402_1_36 q)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_439 :
    OAI.NumberTheory.Beal.Rate → Real → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_392 g) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_441 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat.{0} Int (nat_lit 200000) (@instOfNat (nat_lit 200000)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_442 :
    Real → Real :=
  fun (t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_426 t) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_443 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → @OAI.NumberTheory.Beal.Calibration.Act K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (U t : Real) ↦ ec37776_2402_1_377 K ec_h0 ec_h1 s U t

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_445 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_437 g ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_446 :
    Real → Real :=
  fun (t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_435 t) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_447 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_439 g ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_450 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_439 g ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_452 :
    OAI.NumberTheory.Beal.Rate → Real → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_171 (ec37776_2402_1_450 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_453 :
    OAI.NumberTheory.Beal.Rate → Nat → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) (q : Nat) ↦ ec37776_2402_1_146 (ec37776_2402_1_438 g q) ec37776_2402_1_131

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_454 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_348 K ec_h0 ec_h1 s q A S

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_455 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s q A S

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_456 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_363 K ec_h0 ec_h1 s q A S

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_457 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_367 K ec_h0 ec_h1 s q A S

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_458 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.r g (ec37776_2402_1_30 (@OfNat.ofNat.{0} Int (nat_lit 1000000000) (@instOfNat (nat_lit 1000000000))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_459 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_452 g ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_460 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_171 (ec37776_2402_1_447 g) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_461 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_362 K ec_h0 ec_h1 s q A S inst

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_462 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_350 K ec_h0 ec_h1 s q A S inst

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_463 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_349 K ec_h0 ec_h1 s q A S inst

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_464 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_171 (ec37776_2402_1_445 g) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_465 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_113 (ec37776_2402_1_454 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_466 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_398 g (ec37776_2402_1_427 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_467 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_182 (ec37776_2402_1_463 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_468 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (x : A) ↦ ec37776_2402_1_456 K ec_h0 ec_h1 s q A S x

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_469 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (t : Real) ↦ ec37776_2402_1_429 K ec_h0 ec_h1 s (ec37776_2402_1_415 t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_470 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (t : Real) ↦ ec37776_2402_1_429 K ec_h0 ec_h1 s (ec37776_2402_1_423 t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_471 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_437 g (ec37776_2402_1_422 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_472 :
    Nat → Nat :=
  fun (D : Nat) ↦ ec37776_2402_1_64 (ec37776_2402_1_0 (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat (@CommMonoid.toMonoid.{0} Nat Nat.instCommMonoid)))) D ec37776_2402_1_100

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_474 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_457 K ec_h0 ec_h1 s q A S) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_476 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_454 K ec_h0 ec_h1 s q A S) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_477 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (U t : Real) ↦ ec37776_2402_1_354 K ec_h0 ec_h1 s (ec37776_2402_1_443 K ec_h0 ec_h1 s U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_478 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_463 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_479 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_476 K ec_h0 ec_h1 s q A S ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_480 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_474 K ec_h0 ec_h1 s q A S ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_481 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_476 K ec_h0 ec_h1 s q A S ec37776_2402_1_150

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_483 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_476 K ec_h0 ec_h1 s q A S ec37776_2402_1_164

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_484 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) ↦ ec37776_2402_1_171 (ec37776_2402_1_471 K ec_h0 ec_h1 v g) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_485 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_467 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_486 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_478 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_487 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_479 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_488 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_485 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_489 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_485 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_491 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_487 K ec_h0 ec_h1 s q A S ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_492 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (t : Real) ↦ ec37776_2402_1_405 K ec_h0 ec_h1 (ec37776_2402_1_469 K ec_h0 ec_h1 s t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_493 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (t : Real) ↦ ec37776_2402_1_405 K ec_h0 ec_h1 (ec37776_2402_1_470 K ec_h0 ec_h1 s t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_494 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_486 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_495 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_493 K ec_h0 ec_h1 s t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_496 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_492 K ec_h0 ec_h1 s t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_497 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (A : Type) (inst : Fintype.{0} A), Finite.{1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (A : Type) (inst : Fintype.{0} A) ↦ @Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (ec37776_2402_1_366 K ec_h0 ec_h1 s)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_498 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Real → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ @ec37776_2402_1_352 K ec_h0 ec_h1 s q A S inst (ec37776_2402_1_443 K ec_h0 ec_h1 s U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_499 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_62 (ec37776_2402_1_42 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec37776_2402_1_454 K ec_h0 ec_h1 s q A S) ec37776_2402_1_100

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_500 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_489 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_501 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Real → Real → Nat → Real → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ @ec37776_2402_1_357 K ec_h0 ec_h1 s q A S inst (ec37776_2402_1_443 K ec_h0 ec_h1 s U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_502 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (t : Real) ↦ ec37776_2402_1_496 K ec_h0 ec_h1 s t ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_503 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Nat → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ @ec37776_2402_1_378 K ec_h0 ec_h1 s q A S inst (ec37776_2402_1_443 K ec_h0 ec_h1 s U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_506 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_429 K ec_h0 ec_h1 s (ec37776_2402_1_483 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_507 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_429 K ec_h0 ec_h1 s (ec37776_2402_1_481 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_508 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_400 A ec37776_2402_1_166 (ec37776_2402_1_383 A inst) (ec37776_2402_1_468 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_509 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Finite.{1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_319 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_510 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → OAI.NumberTheory.Beal.Angle :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_330 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_511 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_400 A (ec37776_2402_1_74 (ec37776_2402_1_121 OAI.NumberTheory.Beal.Calibration.Taper.gain.q852aux_2)) (ec37776_2402_1_383 A inst) (ec37776_2402_1_468 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_512 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_146 (ec37776_2402_1_499 K ec_h0 ec_h1 s q A S) (ec37776_2402_1_393 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_514 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_405 K ec_h0 ec_h1 (ec37776_2402_1_506 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_515 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_405 K ec_h0 ec_h1 (ec37776_2402_1_507 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_516 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_508 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_517 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ OAI.NumberTheory.Beal.Angle.η (ec37776_2402_1_510 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_518 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_515 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_519 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_516 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_520 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_514 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_521 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_516 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_147

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Penalty
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open Filter Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)

abbrev model (s : ℝ) (i : LocalModel.ι B) (v : Unit → L.R i) : B :=
  L.lab.scl s * L.lift i (v ())

end OAI.NumberTheory.Beal.Degree
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Thermal
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter Real

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (g : Angle) (n : ℕ) (D E : Band) {t : ℝ}
variable (F : Type) [Field F] [Finite F]

attribute [local instance] OAI.NumberTheory.Beal.Segre.instFiniteModp
abbrev low := ∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ κ * log v.resPrime.val

abbrev wide (t : ℝ) : Probe Z.series g.all (fun _ => F) :=
  Probe.mask g.wide 0 (up t)

end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Upgrade
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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


