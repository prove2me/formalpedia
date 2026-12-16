-- Prove2me | Definitions.hex_99.hex_01.Def_OAIQ844VE223
-- name    : OAIQ844VE223
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:47:01.304553+00:00
-- url     : https://prove2.me/theorems/990198e1-b46f-5899-9d26-5fa6522a4203
-- title:
--   Definitions bundle OAIQ844VE223 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 66 declarations of OpenAI's Lean: 26 definitions and 40 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_49`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1473`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1476`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1483`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1493`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1495`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1496`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1517`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1520`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1521`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1522`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1527`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1530`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1533`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1542`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1549`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1550`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1556`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_448`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_180`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE207`, `OAIQ844VE208`, `OAIQ844VE209`, `OAIQ844VE210` and `OAIQ844VE211` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE235`, `OAIQ844VE236` and `OAIQ844VE237`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_42.hex_43.Def_OAIQ844VE207
import Definitions.hex_43.hex_22.Def_OAIQ844VE208
import Definitions.hex_4b.hex_16.Def_OAIQ844VE209
import Definitions.hex_77.hex_a1.Def_OAIQ844VE210
import Definitions.hex_aa.hex_5d.Def_OAIQ844VE211

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem ec70422_1646_1_1076 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1077 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_123 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1078 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) d t :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1079 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_123 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1209 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) ec70422_1646_1_55 (ec70422_1646_1_1002 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1078 n K I ec_h0 ec70422_1646_1_55 (ec70422_1646_1_674 n K) (ec70422_1646_1_1002 n K I ec_h0) (ec70422_1646_1_1076 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1282 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) ec70422_1646_1_35 (ec70422_1646_1_828 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1078 n K I ec_h0 ec70422_1646_1_35 (ec70422_1646_1_642 n K) (ec70422_1646_1_828 n K I ec_h0) (ec70422_1646_1_1209 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1796 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1076 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1803 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) ec70422_1646_1_55 (ec70422_1646_1_1002 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1209 n K I ec_h0

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49360) ec73929_3569_1_31

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_110 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_3569_1_57 B (ec73929_3569_1_59 B K H a)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_111 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → AddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_4222_1_1912 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_111 A) (ec27162_4222_1_11 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_609 ec27162_4222_1_558) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1727 A D κ H c B S (ec27162_4222_1_1739 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1913 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_609 ec27162_4222_1_558) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1912 A D κ H c B S (ec27162_4222_1_62 A)

omit g in
theorem ec27162_4222_1_1922 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec27162_4222_1_952) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_952 Bool.false (nat_lit 2147483647) (ec27162_4222_1_1913 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1932 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_970 ec27162_4222_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_970 ec27162_4222_1_1212 Bool.false Bool.false (ec27162_4222_1_1922 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1969 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_4222_1_102) (Nat.mul (nat_lit 70) ec27162_4222_1_684) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1547 A D κ H c B S (nat_lit 70) (ec27162_4222_1_1949 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1977 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_4222_1_684) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1542 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1535 A D κ H c B S)) (ec27162_4222_1_1949 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1978 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_4222_1_684) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1977 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_4222_1_1990 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 7922816250965265149737739223039)) ec27162_4222_1_723) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_723 Bool.true (nat_lit 7922816250965265149737739223039) (ec27162_4222_1_1978 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2079 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_970 ec27162_4222_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1932 A D κ H c B S (ec27162_4222_1_1892 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2089 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1381 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1408 ec27162_4222_1_1381) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1408 ec27162_4222_1_1381 Bool.false Bool.true (ec27162_4222_1_2080 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2100 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_505 ec27162_4222_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_784 ec27162_4222_1_714) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1951 A D κ H c B S (ec27162_4222_1_1969 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2101 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_784 ec27162_4222_1_714) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2100 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec27162_4222_1_2103 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 12884901887)) ec27162_4222_1_1094) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1094 Bool.true (nat_lit 12884901887) (ec27162_4222_1_2101 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2112 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1105 ec27162_4222_1_1134) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1105 ec27162_4222_1_1134 Bool.true Bool.false (ec27162_4222_1_2103 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2114 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1106 ec27162_4222_1_1295) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1750 A D κ H c B S (ec27162_4222_1_2079 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2151 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1118 ec27162_4222_1_770) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2092 A D κ H c B S (ec27162_4222_1_1990 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2154 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1296 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1234 ec27162_4222_1_1296) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1234 ec27162_4222_1_1296 Bool.true Bool.true (ec27162_4222_1_2151 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2157 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1174 ec27162_4222_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2007 A D κ H c B S (ec27162_4222_1_2114 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2158 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1456 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1416 ec27162_4222_1_1456) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_1416 ec27162_4222_1_1456 Bool.true Bool.true (ec27162_4222_1_2157 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2165 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1105 ec27162_4222_1_1134) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2112 A D κ H c B S (ec27162_4222_1_2078 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2176 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1234 ec27162_4222_1_1296) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2154 A D κ H c B S (ec27162_4222_1_2165 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2177 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1458 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1393 ec27162_4222_1_1458) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1393 ec27162_4222_1_1458 Bool.true Bool.true (ec27162_4222_1_2176 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2178 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1408 ec27162_4222_1_1381) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_2089 A D κ H c B S (ec27162_4222_1_2171 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2179 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1469 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1473 ec27162_4222_1_1469) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1473 ec27162_4222_1_1469 Bool.true Bool.true (ec27162_4222_1_2178 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2260 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_4222_1_835 A D κ H c S) B → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) (ec27162_4222_1_2239 A D κ H c S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_4222_1_835 A D κ H c S) B) ↦ ec27162_4222_1_120 B (ec27162_4222_1_2239 A D κ H c S) (ec27162_4222_1_2227 A D κ H c B K g) (ec27162_4222_1_2016 A D κ H c B S (ec27162_4222_1_2244 A D κ H c B S ec27162_4222_1_1522 ec27162_4222_1_1527 Bool.true Bool.true (ec27162_4222_1_2200 A D κ H c B S (ec27162_4222_1_2244 A D κ H c B S ec27162_4222_1_1346 ec27162_4222_1_1457 Bool.true Bool.false (ec27162_4222_1_2244 A D κ H c B S ec27162_4222_1_1207 ec27162_4222_1_1227 Bool.true Bool.false (ec27162_4222_1_2252 A D κ H c B S ec27162_4222_1_1204 Bool.true (nat_lit 1638399) (ec27162_4222_1_2085 A D κ H c B S (ec27162_4222_1_2257 A D κ H c B S h))) (ec27162_4222_1_2053 A D κ H c B S)) (ec27162_4222_1_2175 A D κ H c B S))) (ec27162_4222_1_2179 A D κ H c B K S g (ec27162_4222_1_2244 A D κ H c B S ec27162_4222_1_1347 ec27162_4222_1_1409 Bool.true Bool.true (ec27162_4222_1_2163 A D κ H c B S (ec27162_4222_1_2252 A D κ H c B S ec27162_4222_1_1102 Bool.true (nat_lit 107374182399) (ec27162_4222_1_2147 A D κ H c B S (ec27162_4222_1_2259 A D κ H c B K S g h)))) (ec27162_4222_1_2139 A D κ H c B K S g (ec27162_4222_1_2244 A D κ H c B S ec27162_4222_1_1240 ec27162_4222_1_1197 Bool.false Bool.true (ec27162_4222_1_2252 A D κ H c B S ec27162_4222_1_1239 Bool.false (nat_lit 107374182399) (ec27162_4222_1_2169 A D κ H c B S (ec27162_4222_1_117 (ec27162_4222_1_2240 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_2258 A D κ H c B K S g h) (ec27162_4222_1_1780 A D κ H c B S (ec27162_4222_1_2158 A D κ H c B S (ec27162_4222_1_2138 A D κ H c B K S g (ec27162_4222_1_1992 A D κ H c B S (ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_998 ec27162_4222_1_968 Bool.true Bool.true (ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_977 Bool.true (nat_lit 2147483647) (ec27162_4222_1_1895 A D κ H c B S (ec27162_4222_1_2259 A D κ H c B K S g h))) (ec27162_4222_1_1995 A D κ H c B K S g))))))))) (ec27162_4222_1_2252 A D κ H c B S ec27162_4222_1_1185 Bool.true (nat_lit 819199) (ec27162_4222_1_2099 A D κ H c B S h_1))))))))

omit g in
theorem ec27162_4222_1_2261 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) ↦ ec27162_4222_1_2198 A D κ H c B K S g fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_4222_1_835 A D κ H c S) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) (Nat.add ec27162_4222_1_1446 ec27162_4222_1_1498) (ec27162_4222_1_2098 A D κ H c B K S g (ec27162_4222_1_1999 A D κ H c S (ec27162_4222_1_2048 A D κ H c B K S g (ec27162_4222_1_2030 A D κ H c B K S g (ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1171 Bool.false (nat_lit 107374182399) (ec27162_4222_1_1786 A D κ H c S (ec27162_4222_1_119 (ec27162_4222_1_11 A) (ec27162_4222_1_773 A D κ H c S) (ec27162_4222_1_54 A) (ec27162_4222_1_1827 A D κ H c B S (ec27162_4222_1_2133 A D κ H c B K S g (ec27162_4222_1_2256 A D κ H c B S ec27162_4222_1_1229 ec27162_4222_1_1389 Bool.true Bool.false (ec27162_4222_1_2256 A D κ H c B S ec27162_4222_1_1000 ec27162_4222_1_967 Bool.true Bool.true (ec27162_4222_1_2245 A D κ H c B S ec27162_4222_1_971 Bool.true (nat_lit 99) (ec27162_4222_1_1751 A D κ H c B S (ec27162_4222_1_2259 A D κ H c B K S g h))) (ec27162_4222_1_1884 A D κ H c B K S g)) (ec27162_4222_1_1762 A D κ H c B K S g (ec27162_4222_1_2256 A D κ H c B S ec27162_4222_1_1178 ec27162_4222_1_1206 Bool.false Bool.false (ec27162_4222_1_2245 A D κ H c B S ec27162_4222_1_1166 Bool.false (nat_lit 99) (ec27162_4222_1_1818 A D κ H c B S (ec27162_4222_1_120 (ec27162_4222_1_2240 A D κ H c S) (ec27162_4222_1_2239 A D κ H c S) (ec27162_4222_1_2258 A D κ H c B K S g h) (ec27162_4222_1_1957 A D κ H c B S (ec27162_4222_1_2253 A D κ H c B S ec27162_4222_1_1501 ec27162_4222_1_1529 Bool.true Bool.true (ec27162_4222_1_2177 A D κ H c B S (ec27162_4222_1_2253 A D κ H c B S ec27162_4222_1_1328 ec27162_4222_1_1379 Bool.true Bool.false (ec27162_4222_1_2253 A D κ H c B S ec27162_4222_1_1161 ec27162_4222_1_1199 Bool.true Bool.false (ec27162_4222_1_2243 A D κ H c B S ec27162_4222_1_1150 Bool.true (nat_lit 409599) (ec27162_4222_1_2037 A D κ H c B S (ec27162_4222_1_2257 A D κ H c B S h))) (ec27162_4222_1_2011 A D κ H c B S)) (ec27162_4222_1_2159 A D κ H c B S))) (ec27162_4222_1_2174 A D κ H c B K S g (ec27162_4222_1_2167 A D κ H c B S (ec27162_4222_1_2094 A D κ H c B K S g (ec27162_4222_1_2253 A D κ H c B S ec27162_4222_1_1148 ec27162_4222_1_1251 Bool.true Bool.false (ec27162_4222_1_2243 A D κ H c B S ec27162_4222_1_1142 Bool.true (nat_lit 409599) (ec27162_4222_1_2064 A D κ H c B S h_1)) (ec27162_4222_1_2243 A D κ H c B S ec27162_4222_1_1249 Bool.false (nat_lit 429496729599) (ec27162_4222_1_2113 A D κ H c B S (ec27162_4222_1_2260 A D κ H c B K S g h h_1)))))))))))) (ec27162_4222_1_2245 A D κ H c B S ec27162_4222_1_1203 Bool.false (nat_lit 99) (ec27162_4222_1_1705 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27162_4222_1_2235 A D κ H c S) (ec27162_4222_1_2235 A D κ H c S)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27162_4222_1_2239 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_4222_1_2239 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_4222_1_2236 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_4222_1_2239 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_2239 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec27162_4222_1_2236 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_4222_1_1138 A D κ H c S).1 (ec27162_4222_1_1462 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S) (Nat.add ec27162_4222_1_481 ec27162_4222_1_337) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_2236 A D κ H c S) (nat_lit 0) (ec27162_4222_1_98 ec27162_4222_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_4222_1_2232 A D κ H c S)) (ec27162_4222_1_2231 A D κ H c S ec27162_4222_1_23 (ec27162_4222_1_2236 A D κ H c S) ec27162_4222_1_294 (ec27162_4222_1_2237 A D κ H c S)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_2232 A D κ H c S) ec27162_4222_1_481 ec27162_4222_1_337 Bool.true Bool.true (ec27162_4222_1_2238 A D κ H c S ec27162_4222_1_172 (ec27162_4222_1_2233 A D κ H c S) ec27162_4222_1_213 ec27162_4222_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_2232 A D κ H c S) ec27162_4222_1_102 ec27162_4222_1_161 (nat_lit 184467440737095516139) (ec27162_4222_1_2231 A D κ H c S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064596)) (ec27162_4222_1_2241 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_2232 A D κ H c S) (ec27162_4222_1_2236 A D κ H c S) ec27162_4222_1_224 (nat_lit 10) (ec27162_4222_1_2234 A D κ H c S ec27162_4222_1_23 (ec27162_4222_1_2236 A D κ H c S) ec27162_4222_1_294 (ec27162_4222_1_2237 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S) (Nat.add ec27162_4222_1_654 ec27162_4222_1_1091) ec27162_4222_1_172 (ec27162_4222_1_2233 A D κ H c S) (Nat.mul (nat_lit 184467440737095516139) ec27162_4222_1_282) (Nat.mul (nat_lit 10) ec27162_4222_1_425) (ec27162_4222_1_2246 A D κ H c B S (nat_lit 184467440737095516139) (ec27162_4222_1_2251 A D κ H c B S)) (ec27162_4222_1_2250 A D κ H c B S (ec27162_4222_1_2236 A D κ H c S) ec27162_4222_1_425 (nat_lit 10) (ec27162_4222_1_2254 A D κ H c B S ec27162_4222_1_138 (ec27162_4222_1_2236 A D κ H c S) (ec27162_4222_1_825 B) (ec27162_4222_1_2247 A D κ H c B S))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_1279 A D κ H c B S ec27162_4222_1_654 ec27162_4222_1_1091 Bool.true Bool.true (ec27162_4222_1_2249 A D κ H c B S ec27162_4222_1_608 Bool.true (nat_lit 2) (ec27162_4222_1_1276 A D κ H c B S ec27162_4222_1_500 ec27162_4222_1_175 ec27162_4222_1_419 ec27162_4222_1_346 (ec27162_4222_1_2250 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_397 (nat_lit 10) (ec27162_4222_1_2254 A D κ H c B S ec27162_4222_1_87 ec27162_4222_1_475 (ec27162_4222_1_454 B) (ec27162_4222_1_2242 A D κ H c B S))) (ec27162_4222_1_2246 A D κ H c B S (nat_lit 7) (ec27162_4222_1_2251 A D κ H c B S)) ec27162_4222_1_1521)) (ec27162_4222_1_1638 A D κ H c B K S g (ec27162_4222_1_2249 A D κ H c B S ec27162_4222_1_863 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_2248 A D κ H c B S) (ec27162_4222_1_30 B) (ec27162_4222_1_1213 A D κ H c S) ec27162_4222_1_360 ec27162_4222_1_665 (ec27162_4222_1_2254 A D κ H c B S ec27162_4222_1_19 (ec27162_4222_1_30 B) ec27162_4222_1_269 (ec27162_4222_1_1490 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_4222_1_2248 A D κ H c B S) (ec27162_4222_1_2236 A D κ H c S) ec27162_4222_1_510 ec27162_4222_1_428 ec27162_4222_1_431 (ec27162_4222_1_2255 A D κ H c B S ec27162_4222_1_138 (ec27162_4222_1_2236 A D κ H c S) (ec27162_4222_1_825 B) (ec27162_4222_1_2247 A D κ H c B S)) (ec27162_4222_1_1274 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_411 (nat_lit 3) (ec27162_4222_1_2255 A D κ H c B S ec27162_4222_1_87 ec27162_4222_1_475 (ec27162_4222_1_454 B) (ec27162_4222_1_2242 A D κ H c B S)))) (ec27162_4222_1_2260 A D κ H c B K S g h h_1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_2232 A D κ H c S) ec27162_4222_1_231 Bool.true (nat_lit 184467440737095516138) (ec27162_4222_1_2238 A D κ H c S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_2232 A D κ H c S)) (ec27162_4222_1_2234 A D κ H c S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064596)) (ec27162_4222_1_2241 A D κ H c S)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_4222_1_2262 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) (ec27162_4222_1_2261 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2263 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_848 A D κ H c S (ec27162_4222_1_1317 A D κ H c S)))) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_848 A D κ H c S (ec27162_4222_1_1317 A D κ H c S)))) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_848 A D κ H c S (ec27162_4222_1_1317 A D κ H c S)))) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_1363 A D κ H c S) B)) (@ec27162_4222_1_42 (ec27162_4222_1_1137 A D κ H c S) (ec27162_4222_1_1116 A D κ H c S) (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_848 A D κ H c S (ec27162_4222_1_154 _a _a)))) B) (@Fintype.card_prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (ec27162_4222_1_653 A D κ H c S) (ec27162_4222_1_653 A D κ H c S)))) (ec27162_4222_1_2262 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2264 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_1380 A D κ H c S))) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_1380 A D κ H c S))) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_848 A D κ H c S (ec27162_4222_1_1317 A D κ H c S)))) B) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_1380 A D κ H c S))) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_848 A D κ H c S (ec27162_4222_1_1317 A D κ H c S)))) B)) (@ec27162_4222_1_42 (ec27162_4222_1_1334 A D κ H c S) (ec27162_4222_1_1317 A D κ H c S) (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_848 A D κ H c S _a))) B) (@Fintype.card_sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (ec27162_4222_1_1096 A D κ H c S) (ec27162_4222_1_1096 A D κ H c S)))) (ec27162_4222_1_2263 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2265 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1395 A D κ H c S)) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1395 A D κ H c S)) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_1380 A D κ H c S))) B) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1395 A D κ H c S)) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S (ec27162_4222_1_1380 A D κ H c S))) B)) (@ec27162_4222_1_42 (ec27162_4222_1_1387 A D κ H c S) (ec27162_4222_1_1380 A D κ H c S) (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_487 A D κ H c S _a)) B) (@Fintype.card_sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) (ec27162_4222_1_653 A D κ H c S) (ec27162_4222_1_1310 A D κ H c S)))) (ec27162_4222_1_2264 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2266 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1410 A D κ H c S)) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1410 A D κ H c S)) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1395 A D κ H c S)) B) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1410 A D κ H c S)) B) (@LE.le.{0} Real Real.instLE (ec27162_4222_1_15 (ec27162_4222_1_1395 A D κ H c S)) B)) (@ec27162_4222_1_42 (ec27162_4222_1_1410 A D κ H c S) (ec27162_4222_1_1395 A D κ H c S) (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec27162_4222_1_15 _a) B) (@Fintype.card_sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)))) (ec27162_4222_1_134 A D κ H c S) (ec27162_4222_1_1366 A D κ H c S)))) (ec27162_4222_1_2265 A D κ H c B K S g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma card_vars : card (Vars S) ≤ B := by
  exact ((by (try delta OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars); exact (ec27162_4222_1_2266 A D κ H c B K S g)))

end Setup

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_335

omit g in
@[reducible] noncomputable def ec27162_7006_1_1473 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_335) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_335 (ec27162_7006_1_175 K) (ec27162_7006_1_1379 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1476 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_216) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec27162_7006_1_216 (ec27162_7006_1_315 A H) (ec27162_7006_1_1381 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1483 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_476) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_476 (ec27162_7006_1_54 B) ec27162_7006_1_1425

omit g in
@[reducible] noncomputable def ec27162_7006_1_1493 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118836) ec27162_7006_1_33) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118836) ec27162_7006_1_33 (ec27162_7006_1_1445 H B K) ec27162_7006_1_483

omit g in
@[reducible] noncomputable def ec27162_7006_1_1495 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_433) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_433 (ec27162_7006_1_47 K) ec27162_7006_1_1444

omit g in
@[reducible] noncomputable def ec27162_7006_1_1496 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_191 (ec27162_7006_1_1417 H B K) (ec27162_7006_1_592 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1517 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_73 (ec27162_7006_1_1496 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1520 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1449 H B K) (ec27162_7006_1_702 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1521 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_191 (ec27162_7006_1_1441 H B K) (ec27162_7006_1_592 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1522 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ Real.log (ec27162_7006_1_1517 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1527 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1517 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1530 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ Real.exp (ec27162_7006_1_1522 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1532 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_786 A D κ H c S (ec27162_7006_1_1436 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1533 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1467 H B K (ec27162_7006_1_662 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1539 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_100 (ec27162_7006_1_1517 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1542 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1527 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1549 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1532 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1550 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1533 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1556 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec27162_7006_1_1542 A D κ H c B K S)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_163 :
    Nat :=
  ec74239_1292_1_7 ec74239_1292_1_158

@[reducible] noncomputable def ec74239_1292_1_173 :
    Nat :=
  Nat.add ec74239_1292_1_133 ec74239_1292_1_138

@[reducible] noncomputable def ec74239_1292_1_180 :
    Nat :=
  Nat.add ec74239_1292_1_139 ec74239_1292_1_146

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


