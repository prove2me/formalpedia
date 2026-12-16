-- Prove2me | Definitions.hex_7d.hex_d8.Def_OAIQ844VE386
-- name    : OAIQ844VE386
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:40:15.808272+00:00
-- url     : https://prove2.me/theorems/7dd85bb6-f278-562c-a405-a4ae200a2908
-- title:
--   Definitions bundle OAIQ844VE386 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 561 declarations of OpenAI's Lean: 152 definitions and 409 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_228`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_234`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_239`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_277`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_278`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_281`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_287`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_297`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_302`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_305`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_306`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_310`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_317`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_318`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_325`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_326`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_328`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_344`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_318`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_344`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_356`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_378`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_386`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_455`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_473`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_3176_1_479` and 112 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE376`, `OAIQ844VE379` and `OAIQ844VE380` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE395` and `OAIQ844VE396`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_26.Def_OAIQ844VE376
import Definitions.hex_d3.hex_cb.Def_OAIQ844VE379
import Definitions.hex_a2.hex_89.Def_OAIQ844VE380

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
@[reducible] noncomputable def ec73929_4268_1_151 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) (nat_lit 1)) :=
  fun (B K : Real) ↦ ec73929_4268_1_3 (ec73929_4268_1_136 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_9) :=
  ec73929_4268_1_25 ec73929_4268_1_111 ec73929_4268_1_66

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_192 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_9) :=
  fun (B K : Real) ↦ ec73929_4268_1_25 ec73929_4268_1_35 (ec73929_4268_1_151 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73929_4268_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec73929_4268_1_6 ec73929_4268_1_168 ec73929_4268_1_67

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_226 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217 ec73929_4268_1_31 ec73929_4268_1_217 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_229 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_234 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_11) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec73929_4268_1_11 (ec73929_4268_1_223 B K) (ec73929_4268_1_38 B)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_239 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_28) :=
  fun (B K : Real) ↦ ec73929_4268_1_42 (ec73929_4268_1_108 B) (ec73929_4268_1_192 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_240 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_28) :=
  fun (B K : Real) ↦ ec73929_4268_1_42 (ec73929_4268_1_134 B K) ec73929_4268_1_171

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_262 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_43) :=
  fun (B K : Real) ↦ ec73929_4268_1_58 ec73929_4268_1_49 (ec73929_4268_1_239 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_277 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_43) :=
  fun (B K : Real) ↦ ec73929_4268_1_58 (ec73929_4268_1_109 B) (ec73929_4268_1_240 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_278 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_57) :=
  fun (B K : Real) ↦ ec73929_4268_1_62 (ec73929_4268_1_12 B) (ec73929_4268_1_262 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_281 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_21) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec73929_4268_1_21 (ec73929_4268_1_160 B K) (ec73929_4268_1_234 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_287 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_57) :=
  fun (B K : Real) ↦ ec73929_4268_1_62 (ec73929_4268_1_15 K) (ec73929_4268_1_277 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_292 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_46) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec73929_4268_1_46 (ec73929_4268_1_127 B K) (ec73929_4268_1_281 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_294 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_65) :=
  fun (B K : Real) ↦ ec73929_4268_1_79 ec73929_4268_1_176 (ec73929_4268_1_278 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_297 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_65) :=
  fun (B K : Real) ↦ ec73929_4268_1_79 (ec73929_4268_1_136 B K) (ec73929_4268_1_287 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_300 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217 ec73929_4268_1_6 ec73929_4268_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec73929_4268_1_31 ec73929_4268_1_217 ec73929_4268_1_6 ec73929_4268_1_168 ec73929_4268_1_67 ec73929_4268_1_227

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_302 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_56) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec73929_4268_1_56 (ec73929_4268_1_129 B K) (ec73929_4268_1_292 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_305 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_82) :=
  fun (B K : Real) ↦ ec73929_4268_1_86 ec73929_4268_1_111 (ec73929_4268_1_294 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_306 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_82) :=
  fun (B K : Real) ↦ ec73929_4268_1_86 (ec73929_4268_1_108 B) (ec73929_4268_1_297 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_307 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_64 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_308 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) ec73929_4268_1_64 (ec73929_4268_1_302 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_309 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_64 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_310 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_312 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_313 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_310 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73929_4268_1_310 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73929_4268_1_310 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_314 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73929_4268_1_310 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_315 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73929_4268_1_310 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_317 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_89) :=
  fun (B K : Real) ↦ ec73929_4268_1_93 ec73929_4268_1_19 (ec73929_4268_1_305 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_318 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_89) :=
  fun (B K : Real) ↦ ec73929_4268_1_93 (ec73929_4268_1_12 B) (ec73929_4268_1_306 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_321 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_96) :=
  fun (B K : Real) ↦ ec73929_4268_1_102 ec73929_4268_1_18 (ec73929_4268_1_317 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_322 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_106) :=
  fun (B K : Real) ↦ ec73929_4268_1_113 ec73929_4268_1_16 (ec73929_4268_1_321 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_323 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_96) :=
  fun (B K : Real) ↦ ec73929_4268_1_102 ec73929_4268_1_176 (ec73929_4268_1_318 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_325 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_115) :=
  fun (B K : Real) ↦ ec73929_4268_1_118 ec73929_4268_1_17 (ec73929_4268_1_322 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_326 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_106) :=
  fun (B K : Real) ↦ ec73929_4268_1_113 ec73929_4268_1_19 (ec73929_4268_1_323 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_327 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_122) :=
  fun (B K : Real) ↦ ec73929_4268_1_124 (ec73929_4268_1_15 K) (ec73929_4268_1_325 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_328 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_115) :=
  fun (B K : Real) ↦ ec73929_4268_1_118 ec73929_4268_1_18 (ec73929_4268_1_326 B K)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_344 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_122) :=
  fun (B K : Real) ↦ ec73929_4268_1_124 ec73929_4268_1_16 (ec73929_4268_1_328 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_364 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) ec73929_4268_1_56 (ec73929_4268_1_292 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_312 B K ec73929_4268_1_56 (ec73929_4268_1_129 B K) (ec73929_4268_1_292 B K) (ec73929_4268_1_308 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_367 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) ec73929_4268_1_46 (ec73929_4268_1_281 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_312 B K ec73929_4268_1_46 (ec73929_4268_1_127 B K) (ec73929_4268_1_281 B K) (ec73929_4268_1_364 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_369 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) ec73929_4268_1_21 (ec73929_4268_1_234 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_312 B K ec73929_4268_1_21 (ec73929_4268_1_160 B K) (ec73929_4268_1_234 B K) (ec73929_4268_1_367 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_371 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) ec73929_4268_1_11 (ec73929_4268_1_38 B) :=
  fun (B K : Real) ↦ ec73929_4268_1_312 B K ec73929_4268_1_11 (ec73929_4268_1_223 B K) (ec73929_4268_1_38 B) (ec73929_4268_1_369 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_494 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73929_4268_1_310 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ ec73929_4268_1_315 B K

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_498 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec73929_4268_1_64 (ec73929_4268_1_302 B K) ec73929_4268_1_21 (ec73929_4268_1_234 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_369 B K

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec74239_1547_1_408 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367

theorem ec74239_1547_1_415 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_119 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367

theorem ec74239_1547_1_418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_119 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367

theorem ec74239_1547_1_424 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385

theorem ec74239_1547_1_425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385

theorem ec74239_1547_1_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386

theorem ec74239_1547_1_428 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385

theorem ec74239_1547_1_431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386

theorem ec74239_1547_1_437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386

theorem ec74239_1547_1_438 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_427 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_427 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_1547_1_427

theorem ec74239_1547_1_439 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1547_1_433

theorem ec74239_1547_1_441 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1547_1_427

theorem ec74239_1547_1_442 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_427 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_1547_1_427

theorem ec74239_1547_1_443 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_433 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_1547_1_433

theorem ec74239_1547_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6856544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6856544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6856544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_79 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P)

theorem ec74239_1547_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6856544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6856544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6856544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_79 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P)

theorem ec74239_1547_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399

theorem ec74239_1547_1_456 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399

theorem ec74239_1547_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6856544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6856544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6856544) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P)

theorem ec74239_1547_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) ec74239_1547_1_79 (ec74239_1547_1_393 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P)

theorem ec74239_1547_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_449 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_1547_1_449 P)

theorem ec74239_1547_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_1547_1_449 P)

theorem ec74239_1547_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_449 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_449 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_1547_1_449 P)

theorem ec74239_1547_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_250 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_250 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_1547_1_250 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_1547_1_250 P) (ec74239_1547_1_245 P).1)

theorem ec74239_1547_1_478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_73 d) :=
  ec74239_1547_1_110 ec74239_1547_1_470

theorem ec74239_1547_1_479 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470 ec74239_1547_1_73 ec74239_1547_1_470 :=
  ec74239_1547_1_135 ec74239_1547_1_470

theorem ec74239_1547_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_73 d) :=
  ec74239_1547_1_132 ec74239_1547_1_470

theorem ec74239_1547_1_482 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470 d t :=
  ec74239_1547_1_121 ec74239_1547_1_470

theorem ec74239_1547_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_73 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_132 (ec74239_1547_1_472 P)

theorem ec74239_1547_1_484 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_480 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_1547_1_480

theorem ec74239_1547_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_73 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_110 (ec74239_1547_1_472 P)

theorem ec74239_1547_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P) ec74239_1547_1_73 (ec74239_1547_1_472 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_135 (ec74239_1547_1_472 P)

theorem ec74239_1547_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_121 (ec74239_1547_1_472 P)

theorem ec74239_1547_1_490 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1547_1_480

theorem ec74239_1547_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_492 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_492 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_1547_1_492 P)

theorem ec74239_1547_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_492 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_492 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_1547_1_492 P)

theorem ec74239_1547_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8295480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8295480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_115 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)

theorem ec74239_1547_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) ec74239_1547_1_115 (ec74239_1547_1_505 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)

theorem ec74239_1547_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8295480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8295480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_115 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)

theorem ec74239_1547_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8295480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8295480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)

theorem ec74239_1547_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_524 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_524 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_1547_1_524 P)

theorem ec74239_1547_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_524 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_524 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_1547_1_524 P)

theorem ec74239_1547_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_1547_1_524 P)

theorem ec74239_1547_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_524 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_524 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1547_1_524 P)

theorem ec74239_1547_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_1547_1_524 P)

theorem ec74239_1547_1_574 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 ec74239_1547_1_78 ec74239_1547_1_296 :=
  ec74239_1547_1_408 ec74239_1547_1_78 ec74239_1547_1_31 ec74239_1547_1_296 ec74239_1547_1_416

theorem ec74239_1547_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 ec74239_1547_1_37 ec74239_1547_1_330 :=
  ec74239_1547_1_424 ec74239_1547_1_37 ec74239_1547_1_30 ec74239_1547_1_330 ec74239_1547_1_430

theorem ec74239_1547_1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 ec74239_1547_1_46 ec74239_1547_1_239 :=
  ec74239_1547_1_426 ec74239_1547_1_46 ec74239_1547_1_248 ec74239_1547_1_239 ec74239_1547_1_432

theorem ec74239_1547_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) ec74239_1547_1_34 (ec74239_1547_1_340 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_457 P ec74239_1547_1_34 (ec74239_1547_1_47 P) (ec74239_1547_1_340 P) (ec74239_1547_1_458 P)

theorem ec74239_1547_1_595 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470 ec74239_1547_1_38 ec74239_1547_1_240 :=
  ec74239_1547_1_482 ec74239_1547_1_38 ec74239_1547_1_341 ec74239_1547_1_240 ec74239_1547_1_479

theorem ec74239_1547_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P) ec74239_1547_1_38 (ec74239_1547_1_249 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_487 P ec74239_1547_1_38 ec74239_1547_1_341 (ec74239_1547_1_249 P) (ec74239_1547_1_486 P)

theorem ec74239_1547_1_601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 ec74239_1547_1_16 ec74239_1547_1_168 :=
  ec74239_1547_1_426 ec74239_1547_1_16 ec74239_1547_1_29 ec74239_1547_1_168 ec74239_1547_1_578

theorem ec74239_1547_1_603 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 ec74239_1547_1_40 ec74239_1547_1_242 :=
  ec74239_1547_1_408 ec74239_1547_1_40 ec74239_1547_1_29 ec74239_1547_1_242 ec74239_1547_1_574

theorem ec74239_1547_1_606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 ec74239_1547_1_15 ec74239_1547_1_163 :=
  ec74239_1547_1_424 ec74239_1547_1_15 ec74239_1547_1_248 ec74239_1547_1_163 ec74239_1547_1_577

theorem ec74239_1547_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) ec74239_1547_1_22 ec74239_1547_1_141 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_457 P ec74239_1547_1_22 (ec74239_1547_1_253 P) ec74239_1547_1_141 (ec74239_1547_1_580 P)

theorem ec74239_1547_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) ec74239_1547_1_64 ec74239_1547_1_400 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_526 P ec74239_1547_1_64 (ec74239_1547_1_253 P) ec74239_1547_1_400 (ec74239_1547_1_523 P)

theorem ec74239_1547_1_612 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 ec74239_1547_1_470 ec74239_1547_1_13 ec74239_1547_1_156 :=
  ec74239_1547_1_482 ec74239_1547_1_13 ec74239_1547_1_32 ec74239_1547_1_156 ec74239_1547_1_595

theorem ec74239_1547_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec74239_1547_1_73 (ec74239_1547_1_472 P) ec74239_1547_1_13 ec74239_1547_1_156 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_487 P ec74239_1547_1_13 (ec74239_1547_1_47 P) ec74239_1547_1_156 (ec74239_1547_1_596 P)

theorem ec74239_1547_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 ec74239_1547_1_11 ec74239_1547_1_131 :=
  ec74239_1547_1_408 ec74239_1547_1_11 ec74239_1547_1_53 ec74239_1547_1_131 ec74239_1547_1_603

theorem ec74239_1547_1_615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_1547_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_119 ec74239_1547_1_11) :=
  ec74239_1547_1_415 ec74239_1547_1_11 ec74239_1547_1_53 ec74239_1547_1_131 ec74239_1547_1_603

theorem ec74239_1547_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) ec74239_1547_1_45 ec74239_1547_1_261 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_526 P ec74239_1547_1_45 ec74239_1547_1_248 ec74239_1547_1_261 (ec74239_1547_1_609 P)

theorem ec74239_1547_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_295 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)

theorem ec74239_1547_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_295 (ec74239_1547_1_628 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)

theorem ec74239_1547_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_295 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)

theorem ec74239_1547_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)

theorem ec74239_1547_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_1547_1_636 P)

theorem ec74239_1547_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_1547_1_636 P)

theorem ec74239_1547_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_1547_1_636 P)

theorem ec74239_1547_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_1547_1_636 P)

theorem ec74239_1547_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1547_1_636 P)

theorem ec74239_1547_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_1547_1_636 P)

theorem ec74239_1547_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_1547_1_636 P)

theorem ec74239_1547_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1547_1_636 P)

theorem ec74239_1547_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_1547_1_636 P)

theorem ec74239_1547_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) ec74239_1547_1_2 ec74239_1547_1_155 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_526 P ec74239_1547_1_2 ec74239_1547_1_100 ec74239_1547_1_155 (ec74239_1547_1_625 P)

theorem ec74239_1547_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) ec74239_1547_1_53 ec74239_1547_1_310 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec74239_1547_1_53) (Nat.mul n ec74239_1547_1_310) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_645 P ec74239_1547_1_53 ec74239_1547_1_310

theorem ec74239_1547_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_293 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)

theorem ec74239_1547_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_293 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)

theorem ec74239_1547_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_293 (ec74239_1547_1_646 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)

theorem ec74239_1547_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)

theorem ec74239_1547_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_1547_1_650 P)

theorem ec74239_1547_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_1547_1_650 P)

theorem ec74239_1547_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_1547_1_650 P)

theorem ec74239_1547_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_1547_1_650 P)

theorem ec74239_1547_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1547_1_650 P)

theorem ec74239_1547_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_1547_1_650 P)

theorem ec74239_1547_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_1547_1_650 P)

theorem ec74239_1547_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_1547_1_650 P)

theorem ec74239_1547_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1547_1_650 P)

theorem ec74239_1547_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P)) ec74239_1547_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_115 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_522 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8295480)) (ec74239_1547_1_647 P)

theorem ec74239_1547_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_287 (ec74239_1547_1_624 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_287 (ec74239_1547_1_252 P) (ec74239_1547_1_624 P) (ec74239_1547_1_633 P)

theorem ec74239_1547_1_670 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_328 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399 (Nat.add ec74239_1547_1_175 ec74239_1547_1_238) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_328 (nat_lit 0) (ec74239_1547_1_62 ec74239_1547_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec74239_1547_1_445) (ec74239_1547_1_456 ec74239_1547_1_6 ec74239_1547_1_328 ec74239_1547_1_153 ec74239_1547_1_455) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_1547_1_445 ec74239_1547_1_175 ec74239_1547_1_238 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_1547_1_445 ec74239_1547_1_124 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1547_1_445 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_53 (nat_lit 0) ec74239_1547_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec74239_1547_1_445) (ec74239_1547_1_453 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec74239_1547_1_583) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_1547_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec74239_1547_1_53) ec74239_1547_1_328 ec74239_1547_1_133 ec74239_1547_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1547_1_445 ec74239_1547_1_53 ec74239_1547_1_80 (nat_lit 10000000000) (ec74239_1547_1_456 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec74239_1547_1_583)) (ec74239_1547_1_453 ec74239_1547_1_6 ec74239_1547_1_328 ec74239_1547_1_153 ec74239_1547_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec74239_1547_1_328 ec74239_1547_1_53 Bool.false (nat_lit 10000000000) (nat_lit 0) ec74239_1547_1_284)))

theorem ec74239_1547_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_1547_1_8 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_328 (ec74239_1547_1_8 P) ec74239_1547_1_670 (ec74239_1547_1_9 P)

theorem ec74239_1547_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_285 (ec74239_1547_1_631 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_285 (ec74239_1547_1_33 P) (ec74239_1547_1_631 P) (ec74239_1547_1_652 P)

theorem ec74239_1547_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_278 (ec74239_1547_1_620 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_278 (ec74239_1547_1_85 P) (ec74239_1547_1_620 P) (ec74239_1547_1_669 P)

theorem ec74239_1547_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_272 (ec74239_1547_1_626 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_272 (ec74239_1547_1_304 P) (ec74239_1547_1_626 P) (ec74239_1547_1_672 P)

theorem ec74239_1547_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_264 (ec74239_1547_1_617 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_264 (ec74239_1547_1_317 P) (ec74239_1547_1_617 P) (ec74239_1547_1_673 P)

theorem ec74239_1547_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_269 (ec74239_1547_1_622 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_269 (ec74239_1547_1_127 P) (ec74239_1547_1_622 P) (ec74239_1547_1_674 P)

theorem ec74239_1547_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_254 (ec74239_1547_1_611 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_254 (ec74239_1547_1_127 P) (ec74239_1547_1_611 P) (ec74239_1547_1_675 P)

theorem ec74239_1547_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_255 (ec74239_1547_1_616 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_255 (ec74239_1547_1_447 P) (ec74239_1547_1_616 P) (ec74239_1547_1_676 P)

theorem ec74239_1547_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_246 (ec74239_1547_1_605 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_246 (ec74239_1547_1_47 P) (ec74239_1547_1_605 P) (ec74239_1547_1_677 P)

theorem ec74239_1547_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_247 (ec74239_1547_1_600 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_247 (ec74239_1547_1_469 P) (ec74239_1547_1_600 P) (ec74239_1547_1_678 P)

theorem ec74239_1547_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_233 (ec74239_1547_1_594 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_233 (ec74239_1547_1_253 P) (ec74239_1547_1_594 P) (ec74239_1547_1_679 P)

theorem ec74239_1547_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_226 (ec74239_1547_1_588 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_226 (ec74239_1547_1_49 P) (ec74239_1547_1_588 P) (ec74239_1547_1_681 P)

theorem ec74239_1547_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (ec74239_1547_1_74 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_293 ec74239_1547_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_651 P ec74239_1547_1_235 (ec74239_1547_1_74 P) (ec74239_1547_1_590 P) (ec74239_1547_1_680 P)

theorem ec74239_1547_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_235 (ec74239_1547_1_590 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_235 (ec74239_1547_1_74 P) (ec74239_1547_1_590 P) (ec74239_1547_1_680 P)

theorem ec74239_1547_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_213 (ec74239_1547_1_570 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_213 (ec74239_1547_1_241 P) (ec74239_1547_1_570 P) (ec74239_1547_1_682 P)

theorem ec74239_1547_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)) (ec74239_1547_1_241 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_295 ec74239_1547_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_632 P ec74239_1547_1_213 (ec74239_1547_1_241 P) (ec74239_1547_1_570 P) (ec74239_1547_1_682 P)

theorem ec74239_1547_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_223 (ec74239_1547_1_582 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_223 (ec74239_1547_1_139 P) (ec74239_1547_1_582 P) (ec74239_1547_1_684 P)

theorem ec74239_1547_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_182 (ec74239_1547_1_542 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_182 (ec74239_1547_1_259 P) (ec74239_1547_1_542 P) (ec74239_1547_1_685 P)

theorem ec74239_1547_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_210 (ec74239_1547_1_569 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_210 (ec74239_1547_1_49 P) (ec74239_1547_1_569 P) (ec74239_1547_1_687 P)

theorem ec74239_1547_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)) (ec74239_1547_1_63 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_295 ec74239_1547_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_632 P ec74239_1547_1_165 (ec74239_1547_1_63 P) (ec74239_1547_1_518 P) (ec74239_1547_1_688 P)

theorem ec74239_1547_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_165 (ec74239_1547_1_518 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_165 (ec74239_1547_1_63 P) (ec74239_1547_1_518 P) (ec74239_1547_1_688 P)

theorem ec74239_1547_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_185 (ec74239_1547_1_546 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_185 (ec74239_1547_1_241 P) (ec74239_1547_1_546 P) (ec74239_1547_1_689 P)

theorem ec74239_1547_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_112 (ec74239_1547_1_497 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_112 (ec74239_1547_1_0 P) (ec74239_1547_1_497 P) (ec74239_1547_1_691 P)

theorem ec74239_1547_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_160 (ec74239_1547_1_488 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_160 (ec74239_1547_1_259 P) (ec74239_1547_1_488 P) (ec74239_1547_1_692 P)

theorem ec74239_1547_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_70 (ec74239_1547_1_471 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_70 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_471 P) (ec74239_1547_1_693 P)

theorem ec74239_1547_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_123 (ec74239_1547_1_440 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_123 (ec74239_1547_1_63 P) (ec74239_1547_1_440 P) (ec74239_1547_1_694 P)

theorem ec74239_1547_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_36 ec74239_1547_1_334 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_36 (ec74239_1547_1_250 P) ec74239_1547_1_334 (ec74239_1547_1_695 P)

theorem ec74239_1547_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 1023)) ec74239_1547_1_545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_545 Bool.false (nat_lit 1023) (ec74239_1547_1_658 P (ec74239_1547_1_139 P) (ec74239_1547_1_33 P) ec74239_1547_1_387 ec74239_1547_1_465 (ec74239_1547_1_649 P ec74239_1547_1_223 (ec74239_1547_1_139 P) (ec74239_1547_1_582 P) (ec74239_1547_1_684 P)) (ec74239_1547_1_651 P ec74239_1547_1_285 (ec74239_1547_1_33 P) (ec74239_1547_1_631 P) (ec74239_1547_1_652 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_1547_1_97 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H_lo P) (ec74239_1547_1_107 P)))

theorem ec74239_1547_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_436 ec74239_1547_1_557) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_637 P (ec74239_1547_1_317 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_85 P) (ec74239_1547_1_252 P)) ec74239_1547_1_436 ec74239_1547_1_557 (ec74239_1547_1_634 P ec74239_1547_1_264 (ec74239_1547_1_317 P) (ec74239_1547_1_617 P) (ec74239_1547_1_673 P)) (ec74239_1547_1_639 P (ec74239_1547_1_85 P) (ec74239_1547_1_252 P) ec74239_1547_1_452 ec74239_1547_1_464 (ec74239_1547_1_632 P ec74239_1547_1_278 (ec74239_1547_1_85 P) (ec74239_1547_1_620 P) (ec74239_1547_1_669 P)) (ec74239_1547_1_632 P ec74239_1547_1_287 (ec74239_1547_1_252 P) (ec74239_1547_1_624 P) (ec74239_1547_1_633 P))) ((ec74239_1547_1_283 P).2.2.2.2.2.2.2.2.2.2.1 ((ec74239_1547_1_283 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_1547_1_0 P) (ec74239_1547_1_63 P) (ec74239_1547_1_27 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)) ((ec74239_1547_1_200 P).1 (ec74239_1547_1_671 P))))

theorem ec74239_1547_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_1547_1_0 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_293 ec74239_1547_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_649 P ec74239_1547_1_81 (ec74239_1547_1_0 P) (ec74239_1547_1_378 P) (ec74239_1547_1_696 P)

theorem ec74239_1547_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (ec74239_1547_1_0 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_293 ec74239_1547_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_651 P ec74239_1547_1_81 (ec74239_1547_1_0 P) (ec74239_1547_1_378 P) (ec74239_1547_1_696 P)

theorem ec74239_1547_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_81 (ec74239_1547_1_378 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_81 (ec74239_1547_1_0 P) (ec74239_1547_1_378 P) (ec74239_1547_1_696 P)

theorem ec74239_1547_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (ec74239_1547_1_127 P) ec74239_1547_1_434 → @Eq.{1} Real (ec74239_1547_1_127 P) (ec74239_1547_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_359 ec74239_1547_1_434) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_661 P (ec74239_1547_1_63 P) (ec74239_1547_1_127 P) ec74239_1547_1_359 ec74239_1547_1_434 (ec74239_1547_1_649 P ec74239_1547_1_123 (ec74239_1547_1_63 P) (ec74239_1547_1_440 P) (ec74239_1547_1_694 P))

theorem ec74239_1547_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P) ec74239_1547_1_14 ec74239_1547_1_154 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_635 P ec74239_1547_1_14 ec74239_1547_1_248 ec74239_1547_1_154 (ec74239_1547_1_697 P)

theorem ec74239_1547_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)) ec74239_1547_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_295 ec74239_1547_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_632 P ec74239_1547_1_14 ec74239_1547_1_248 ec74239_1547_1_154 (ec74239_1547_1_697 P)

theorem ec74239_1547_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (ec74239_1547_1_292 P) ec74239_1547_1_474 → @LT.lt.{0} Real Real.instLT (ec74239_1547_1_263 P) (ec74239_1547_1_292 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_376 ec74239_1547_1_474) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_662 P (ec74239_1547_1_263 P) (ec74239_1547_1_292 P) ec74239_1547_1_376 ec74239_1547_1_474 (ec74239_1547_1_654 P (ec74239_1547_1_259 P) ec74239_1547_1_361 (nat_lit 65536) (ec74239_1547_1_649 P ec74239_1547_1_160 (ec74239_1547_1_259 P) (ec74239_1547_1_488 P) (ec74239_1547_1_692 P)))

theorem ec74239_1547_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) ec74239_1547_1_88 ec74239_1547_1_313 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_250 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_332 ec74239_1547_1_313) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_639 P (ec74239_1547_1_250 P) ec74239_1547_1_88 ec74239_1547_1_332 ec74239_1547_1_313 (ec74239_1547_1_632 P ec74239_1547_1_36 (ec74239_1547_1_250 P) ec74239_1547_1_334 (ec74239_1547_1_695 P))

theorem ec74239_1547_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 11468799)) ec74239_1547_1_584) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_584 Bool.false (nat_lit 11468799) (ec74239_1547_1_699 P)

theorem ec74239_1547_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_556 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_548 ec74239_1547_1_556) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_548 ec74239_1547_1_556 Bool.false Bool.true (ec74239_1547_1_698 P)

theorem ec74239_1547_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_469 P) (ec74239_1547_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_403 ec74239_1547_1_412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_657 P (ec74239_1547_1_469 P) (ec74239_1547_1_447 P) ec74239_1547_1_403 ec74239_1547_1_412 (ec74239_1547_1_649 P ec74239_1547_1_247 (ec74239_1547_1_469 P) (ec74239_1547_1_600 P) (ec74239_1547_1_678 P)) (ec74239_1547_1_651 P ec74239_1547_1_255 (ec74239_1547_1_447 P) (ec74239_1547_1_616 P) (ec74239_1547_1_676 P))

theorem ec74239_1547_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)) ec74239_1547_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_295 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_632 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3634552341260610131957063078772735300)) (ec74239_1547_1_705 P)

theorem ec74239_1547_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_295 (ec74239_1547_1_628 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_1547_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_295 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_634 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3634552341260610131957063078772735300)) (ec74239_1547_1_705 P)

theorem ec74239_1547_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_403 ec74239_1547_1_412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_712 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_1547_1_447 P)).2

theorem ec74239_1547_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_293 ec74239_1547_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_649 P ec74239_1547_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_337 P) (ec74239_1547_1_702 P)

theorem ec74239_1547_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_293 ec74239_1547_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_651 P ec74239_1547_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_337 P) (ec74239_1547_1_702 P)

theorem ec74239_1547_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_42 (ec74239_1547_1_337 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_337 P) (ec74239_1547_1_702 P)

theorem ec74239_1547_1_719 :
    @LT.lt.{0} Real Real.instLT ec74239_1547_1_103 ec74239_1547_1_57 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 (Nat.add ec74239_1547_1_327 ec74239_1547_1_515) ec74239_1547_1_103 ec74239_1547_1_57 (Nat.mul (nat_lit 5865) ec74239_1547_1_180) (Nat.mul (nat_lit 256) ec74239_1547_1_166) (ec74239_1547_1_419 ec74239_1547_1_53 ec74239_1547_1_180 (nat_lit 5865) (ec74239_1547_1_418 ec74239_1547_1_11 ec74239_1547_1_53 ec74239_1547_1_131 ec74239_1547_1_603)) (ec74239_1547_1_422 ec74239_1547_1_32 ec74239_1547_1_166 (nat_lit 256) (ec74239_1547_1_415 (nat_lit 1) ec74239_1547_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec74239_1547_1_614)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) (ec74239_1547_1_423 ec74239_1547_1_327 ec74239_1547_1_515 Bool.true Bool.true (ec74239_1547_1_421 ec74239_1547_1_305 Bool.true (nat_lit 12799) (ec74239_1547_1_420 ec74239_1547_1_87 ec74239_1547_1_59 ec74239_1547_1_216 ec74239_1547_1_228 (ec74239_1547_1_491 (nat_lit 69) ec74239_1547_1_615) (ec74239_1547_1_419 ec74239_1547_1_29 ec74239_1547_1_214 (nat_lit 100) (ec74239_1547_1_418 ec74239_1547_1_40 ec74239_1547_1_29 ec74239_1547_1_242 ec74239_1547_1_574)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 (Nat.add ec74239_1547_1_273 ec74239_1547_1_282) ec74239_1547_1_87 ec74239_1547_1_59 (Nat.mul (nat_lit 69) ec74239_1547_1_109) (Nat.mul (nat_lit 100) ec74239_1547_1_170) (ec74239_1547_1_443 ec74239_1547_1_53 ec74239_1547_1_109 (nat_lit 69) (ec74239_1547_1_437 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec74239_1547_1_601)) (ec74239_1547_1_439 ec74239_1547_1_29 ec74239_1547_1_170 (nat_lit 100) (ec74239_1547_1_431 ec74239_1547_1_16 ec74239_1547_1_29 ec74239_1547_1_168 ec74239_1547_1_578)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_1547_1_433 ec74239_1547_1_273 ec74239_1547_1_282 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1547_1_433 ec74239_1547_1_87 ec74239_1547_1_258 ec74239_1547_1_172 ec74239_1547_1_220 (ec74239_1547_1_439 ec74239_1547_1_53 ec74239_1547_1_111 (nat_lit 69) (ec74239_1547_1_431 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec74239_1547_1_601)) (ec74239_1547_1_443 ec74239_1547_1_248 ec74239_1547_1_188 (nat_lit 100) (ec74239_1547_1_437 ec74239_1547_1_46 ec74239_1547_1_248 ec74239_1547_1_239 ec74239_1547_1_432)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_1547_1_433 ec74239_1547_1_270 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_1547_1_433 ec74239_1547_1_248 ec74239_1547_1_29 ec74239_1547_1_183 ec74239_1547_1_152 (ec74239_1547_1_431 ec74239_1547_1_46 ec74239_1547_1_248 ec74239_1547_1_239 ec74239_1547_1_432) (ec74239_1547_1_437 ec74239_1547_1_16 ec74239_1547_1_29 ec74239_1547_1_168 ec74239_1547_1_578) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec74239_1547_1_423 ec74239_1547_1_342 ec74239_1547_1_392 Bool.true Bool.false (ec74239_1547_1_421 ec74239_1547_1_323 Bool.true (nat_lit 99) (ec74239_1547_1_420 ec74239_1547_1_99 ec74239_1547_1_56 ec74239_1547_1_206 ec74239_1547_1_234 (ec74239_1547_1_491 (nat_lit 20493) ec74239_1547_1_615) (ec74239_1547_1_419 ec74239_1547_1_31 ec74239_1547_1_227 (nat_lit 1280) (ec74239_1547_1_418 ec74239_1547_1_78 ec74239_1547_1_31 ec74239_1547_1_296 ec74239_1547_1_416)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 (Nat.add ec74239_1547_1_288 ec74239_1547_1_289) ec74239_1547_1_99 ec74239_1547_1_56 (Nat.mul (nat_lit 20493) ec74239_1547_1_126) (Nat.mul (nat_lit 1280) ec74239_1547_1_173) (ec74239_1547_1_357 ec74239_1547_1_53 ec74239_1547_1_126 (nat_lit 20493) (ec74239_1547_1_349 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec74239_1547_1_581)) (ec74239_1547_1_360 ec74239_1547_1_31 ec74239_1547_1_173 (nat_lit 1280) (ec74239_1547_1_350 ec74239_1547_1_21 ec74239_1547_1_31 ec74239_1547_1_149 ec74239_1547_1_541)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_1547_1_351 ec74239_1547_1_288 ec74239_1547_1_289 Bool.true Bool.false (ec74239_1547_1_356 ec74239_1547_1_275 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1547_1_351 ec74239_1547_1_99 ec74239_1547_1_60 ec74239_1547_1_157 ec74239_1547_1_209 (ec74239_1547_1_360 ec74239_1547_1_53 ec74239_1547_1_113 (nat_lit 20493) (ec74239_1547_1_350 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec74239_1547_1_581)) (ec74239_1547_1_357 ec74239_1547_1_30 ec74239_1547_1_194 (nat_lit 12800) (ec74239_1547_1_349 ec74239_1547_1_44 ec74239_1547_1_30 ec74239_1547_1_244 ec74239_1547_1_348)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 (Nat.add ec74239_1547_1_280 ec74239_1547_1_299) ec74239_1547_1_99 ec74239_1547_1_60 (Nat.mul (nat_lit 20493) ec74239_1547_1_117) (Nat.mul (nat_lit 12800) ec74239_1547_1_179) (ec74239_1547_1_442 ec74239_1547_1_53 ec74239_1547_1_117 (nat_lit 20493) (ec74239_1547_1_428 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec74239_1547_1_606)) (ec74239_1547_1_441 ec74239_1547_1_30 ec74239_1547_1_179 (nat_lit 12800) (ec74239_1547_1_425 ec74239_1547_1_37 ec74239_1547_1_30 ec74239_1547_1_330 ec74239_1547_1_430)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_1547_1_427 ec74239_1547_1_280 ec74239_1547_1_299 Bool.true Bool.false (ec74239_1547_1_438 ec74239_1547_1_265 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1547_1_427 ec74239_1547_1_87 ec74239_1547_1_258 ec74239_1547_1_167 ec74239_1547_1_198 (ec74239_1547_1_441 ec74239_1547_1_53 ec74239_1547_1_118 (nat_lit 69) (ec74239_1547_1_425 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec74239_1547_1_606)) (ec74239_1547_1_442 ec74239_1547_1_248 ec74239_1547_1_164 (nat_lit 100) (ec74239_1547_1_428 ec74239_1547_1_15 ec74239_1547_1_248 ec74239_1547_1_163 ec74239_1547_1_577)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec74239_1547_1_438 ec74239_1547_1_286 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec74239_1547_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_1547_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_1547_1_30) ec74239_1547_1_184 ec74239_1547_1_212 (ec74239_1547_1_441 ec74239_1547_1_248 ec74239_1547_1_144 (nat_lit 594) (ec74239_1547_1_425 ec74239_1547_1_15 ec74239_1547_1_248 ec74239_1547_1_163 ec74239_1547_1_577)) (ec74239_1547_1_442 ec74239_1547_1_30 ec74239_1547_1_178 (nat_lit 256) (ec74239_1547_1_428 ec74239_1547_1_37 ec74239_1547_1_30 ec74239_1547_1_330 ec74239_1547_1_430)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec74239_1547_1_356 ec74239_1547_1_274 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_1547_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1547_1_30) ec74239_1547_1_31 ec74239_1547_1_215 ec74239_1547_1_143 (ec74239_1547_1_360 ec74239_1547_1_30 ec74239_1547_1_181 (nat_lit 10) (ec74239_1547_1_350 ec74239_1547_1_44 ec74239_1547_1_30 ec74239_1547_1_244 ec74239_1547_1_348)) (ec74239_1547_1_349 ec74239_1547_1_21 ec74239_1547_1_31 ec74239_1547_1_149 ec74239_1547_1_541) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec74239_1547_1_421 ec74239_1547_1_380 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_1547_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_1547_1_61 ec74239_1547_1_31) ec74239_1547_1_32 ec74239_1547_1_318 ec74239_1547_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec74239_1547_1_409 ec74239_1547_1_61 ec74239_1547_1_31 ec74239_1547_1_230 ec74239_1547_1_229 (ec74239_1547_1_422 ec74239_1547_1_29 ec74239_1547_1_208 (nat_lit 10) (ec74239_1547_1_415 ec74239_1547_1_40 ec74239_1547_1_29 ec74239_1547_1_242 ec74239_1547_1_574)) (ec74239_1547_1_415 ec74239_1547_1_78 ec74239_1547_1_31 ec74239_1547_1_296 ec74239_1547_1_416)) (ec74239_1547_1_418 (nat_lit 1) ec74239_1547_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec74239_1547_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))))))

theorem ec74239_1547_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14) ec74239_1547_1_248) (Nat.mul (nat_lit 14) ec74239_1547_1_322) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_645 P ec74239_1547_1_248 ec74239_1547_1_322 (nat_lit 14) (ec74239_1547_1_706 P)

theorem ec74239_1547_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) ec74239_1547_1_88 ec74239_1547_1_325 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_0 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_345 ec74239_1547_1_325) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_660 P (ec74239_1547_1_0 P) ec74239_1547_1_88 ec74239_1547_1_345 ec74239_1547_1_325 (ec74239_1547_1_701 P)

theorem ec74239_1547_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (ec74239_1547_1_63 P) ec74239_1547_1_358 → @LE.le.{0} Real Real.instLE (ec74239_1547_1_0 P) (ec74239_1547_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_347 ec74239_1547_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_658 P (ec74239_1547_1_0 P) (ec74239_1547_1_63 P) ec74239_1547_1_347 ec74239_1547_1_358 (ec74239_1547_1_700 P)

theorem ec74239_1547_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_1547_1_53)) (Nat.mul (nat_lit 18446744073709551616) ec74239_1547_1_307) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_643 P ec74239_1547_1_53 ec74239_1547_1_307 (nat_lit 18446744073709551616) (ec74239_1547_1_714 P)

theorem ec74239_1547_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_1547_1_53) (Nat.mul (nat_lit 1048576) ec74239_1547_1_310) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_648 P (nat_lit 1048576) (ec74239_1547_1_713 P)

theorem ec74239_1547_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_253 P) (ec74239_1547_1_66 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_414 ec74239_1547_1_397) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_638 P (ec74239_1547_1_66 P) (ec74239_1547_1_253 P) ec74239_1547_1_414 ec74239_1547_1_397 (ec74239_1547_1_643 P (ec74239_1547_1_47 P) ec74239_1547_1_407 (nat_lit 280) (ec74239_1547_1_634 P ec74239_1547_1_246 (ec74239_1547_1_47 P) (ec74239_1547_1_605 P) (ec74239_1547_1_677 P))) (ec74239_1547_1_632 P ec74239_1547_1_233 (ec74239_1547_1_253 P) (ec74239_1547_1_594 P) (ec74239_1547_1_679 P))

theorem ec74239_1547_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) ec74239_1547_1_4 ec74239_1547_1_171 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_653 P ec74239_1547_1_4 (ec74239_1547_1_250 P) ec74239_1547_1_171 (ec74239_1547_1_718 P)

theorem ec74239_1547_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (ec74239_1547_1_250 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_293 ec74239_1547_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_651 P ec74239_1547_1_4 (ec74239_1547_1_250 P) ec74239_1547_1_171 (ec74239_1547_1_718 P)

theorem ec74239_1547_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_1547_1_250 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_293 ec74239_1547_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_649 P ec74239_1547_1_4 (ec74239_1547_1_250 P) ec74239_1547_1_171 (ec74239_1547_1_718 P)

theorem ec74239_1547_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_414 ec74239_1547_1_397) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_727 P (ec74239_1547_1_202 P)

theorem ec74239_1547_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (ec74239_1547_1_49 P) ec74239_1547_1_384 → @Eq.{1} Real (ec74239_1547_1_49 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_329 ec74239_1547_1_384) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_661 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_49 P) ec74239_1547_1_329 ec74239_1547_1_384 (ec74239_1547_1_716 P)

theorem ec74239_1547_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 1023)) ec74239_1547_1_543) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_543 Bool.false (nat_lit 1023) (ec74239_1547_1_715 P)

theorem ec74239_1547_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (Nat.add (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 16384) ec74239_1547_1_446) ec74239_1547_1_395)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) s → @LE.le.{0} Real Real.instLE (ec74239_1547_1_74 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec74239_1547_1_304 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P) (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) (ec74239_1547_1_74 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec74239_1547_1_304 P)) ec74239_1547_1_395 (Nat.mul (nat_lit 16384) ec74239_1547_1_446) (ec74239_1547_1_683 P) (ec74239_1547_1_654 P (ec74239_1547_1_304 P) ec74239_1547_1_446 (nat_lit 16384) (ec74239_1547_1_649 P ec74239_1547_1_272 (ec74239_1547_1_304 P) (ec74239_1547_1_626 P) (ec74239_1547_1_672 P)))

theorem ec74239_1547_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (Nat.add (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) (Nat.mul (Nat.succ (nat_lit 624)) (Nat.add (Nat.mul (nat_lit 16384) ec74239_1547_1_446) ec74239_1547_1_395)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) s → @LE.le.{0} Real Real.instLE (ec74239_1547_1_74 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec74239_1547_1_304 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_735 P (nat_lit 624)

theorem ec74239_1547_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) s → @LE.le.{0} Real Real.instLE (ec74239_1547_1_74 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec74239_1547_1_304 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_736 P (@Eq.refl.{1} Bool Bool.true)

theorem ec74239_1547_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) Bool.true → @LE.le.{0} Real Real.instLE (ec74239_1547_1_74 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec74239_1547_1_304 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_737 P Bool.true

theorem ec74239_1547_1_739 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_480 (Nat.add ec74239_1547_1_161 ec74239_1547_1_196) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1547_1_480 ec74239_1547_1_103 ec74239_1547_1_57 ec74239_1547_1_161 ec74239_1547_1_196 (ec74239_1547_1_490 ec74239_1547_1_53 ec74239_1547_1_120 (nat_lit 5865) (ec74239_1547_1_481 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec74239_1547_1_612)) (ec74239_1547_1_484 ec74239_1547_1_32 ec74239_1547_1_145 (nat_lit 256) (ec74239_1547_1_478 ec74239_1547_1_13 ec74239_1547_1_32 ec74239_1547_1_156 ec74239_1547_1_595)) ec74239_1547_1_719

theorem ec74239_1547_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add (nat_lit 0) ec74239_1547_1_310) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_641 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_53 (nat_lit 0) ec74239_1547_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_1547_1_636 P)) (ec74239_1547_1_713 P)

theorem ec74239_1547_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add (nat_lit 0) ec74239_1547_1_310) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_740 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec74239_1547_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (ec74239_1547_1_241 P) ec74239_1547_1_383 → @LT.lt.{0} Real Real.instLT ec74239_1547_1_90 (ec74239_1547_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_319 ec74239_1547_1_383) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_641 P ec74239_1547_1_90 (ec74239_1547_1_241 P) ec74239_1547_1_319 ec74239_1547_1_383 (ec74239_1547_1_724 P)

theorem ec74239_1547_1_743 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_480 ec74239_1547_1_281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_480 (Nat.add ec74239_1547_1_266 ec74239_1547_1_281) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_1547_1_480 ec74239_1547_1_266 ec74239_1547_1_281 Bool.true Bool.false ec74239_1547_1_739

theorem ec74239_1547_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) ec74239_1547_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_293 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_651 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8286905786221584896033160831753867264)) (ec74239_1547_1_728 P)

theorem ec74239_1547_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_293 (ec74239_1547_1_646 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_1547_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_293 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_649 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8286905786221584896033160831753867264)) (ec74239_1547_1_728 P)

theorem ec74239_1547_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec74239_1547_1_540) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_540 Bool.false (nat_lit 8191999) (ec74239_1547_1_731 P)

theorem ec74239_1547_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec74239_1547_1_336 → @LE.le.{0} Real Real.instLE (ec74239_1547_1_250 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_312 ec74239_1547_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_658 P (ec74239_1547_1_250 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec74239_1547_1_312 ec74239_1547_1_336 (ec74239_1547_1_730 P)

theorem ec74239_1547_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) ec74239_1547_1_88 ec74239_1547_1_325 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_250 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_324 ec74239_1547_1_325) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_660 P (ec74239_1547_1_250 P) ec74239_1547_1_88 ec74239_1547_1_324 ec74239_1547_1_325 (ec74239_1547_1_729 P)

theorem ec74239_1547_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 908638085315152532102618838694952959)) ec74239_1547_1_316) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_316 Bool.true (nat_lit 908638085315152532102618838694952959) (ec74239_1547_1_741 P)

theorem ec74239_1547_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_1547_1_53) (Nat.mul (nat_lit 1048576) ec74239_1547_1_309) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_659 P ec74239_1547_1_53 ec74239_1547_1_309 (nat_lit 1048576) (ec74239_1547_1_744 P)

theorem ec74239_1547_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_1547_1_53)) (Nat.mul (nat_lit 18446744073709551616) ec74239_1547_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_654 P ec74239_1547_1_53 ec74239_1547_1_306 (nat_lit 18446744073709551616) (ec74239_1547_1_745 P)

theorem ec74239_1547_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_127 P) (ec74239_1547_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_364 ec74239_1547_1_410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_638 P (ec74239_1547_1_63 P) (ec74239_1547_1_127 P) ec74239_1547_1_364 ec74239_1547_1_410 (ec74239_1547_1_634 P ec74239_1547_1_165 (ec74239_1547_1_63 P) (ec74239_1547_1_518 P) (ec74239_1547_1_688 P)) (ec74239_1547_1_632 P ec74239_1547_1_254 (ec74239_1547_1_127 P) (ec74239_1547_1_611 P) (ec74239_1547_1_675 P))

theorem ec74239_1547_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_364 ec74239_1547_1_410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_752 P (ec74239_1547_1_84 P)

theorem ec74239_1547_1_754 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_480 (Nat.add ec74239_1547_1_266 ec74239_1547_1_281) (Bool.or Bool.true Bool.false) :=
  ec74239_1547_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_1547_1_480 ec74239_1547_1_268 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_1547_1_480 ec74239_1547_1_32 ec74239_1547_1_341 ec74239_1547_1_142 ec74239_1547_1_199 (ec74239_1547_1_481 ec74239_1547_1_13 ec74239_1547_1_32 ec74239_1547_1_156 ec74239_1547_1_595) (ec74239_1547_1_478 ec74239_1547_1_38 ec74239_1547_1_341 ec74239_1547_1_240 ec74239_1547_1_479) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec74239_1547_1_328 Bool.false (nat_lit 10000000000) (nat_lit 1) ec74239_1547_1_284)))

theorem ec74239_1547_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add (nat_lit 0) ec74239_1547_1_309) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_662 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_53 (nat_lit 0) ec74239_1547_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_1547_1_650 P)) (ec74239_1547_1_744 P)

theorem ec74239_1547_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add (nat_lit 0) ec74239_1547_1_309) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_755 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec74239_1547_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (ec74239_1547_1_241 P) ec74239_1547_1_373 → @LT.lt.{0} Real Real.instLT ec74239_1547_1_90 (ec74239_1547_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_314 ec74239_1547_1_373) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_662 P ec74239_1547_1_90 (ec74239_1547_1_241 P) ec74239_1547_1_314 ec74239_1547_1_373 (ec74239_1547_1_751 P)

theorem ec74239_1547_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 11468799)) ec74239_1547_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_534 Bool.false (nat_lit 11468799) (ec74239_1547_1_753 P)

theorem ec74239_1547_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 2071726446555396221986704364548390911)) ec74239_1547_1_315) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_315 Bool.true (nat_lit 2071726446555396221986704364548390911) (ec74239_1547_1_756 P)

theorem ec74239_1547_1_760 :
    @LT.lt.{0} Real Real.instLT ec74239_1547_1_103 ec74239_1547_1_353 :=
  ec74239_1547_1_122 ec74239_1547_1_470 (Nat.add ec74239_1547_1_266 ec74239_1547_1_281) ec74239_1547_1_103 ec74239_1547_1_353 ec74239_1547_1_148 (Nat.mul (nat_lit 256) ec74239_1547_1_189) (ec74239_1547_1_484 ec74239_1547_1_53 ec74239_1547_1_114 (nat_lit 5865) (ec74239_1547_1_478 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec74239_1547_1_612)) (ec74239_1547_1_490 ec74239_1547_1_341 ec74239_1547_1_189 (nat_lit 256) (ec74239_1547_1_481 ec74239_1547_1_38 ec74239_1547_1_341 ec74239_1547_1_240 ec74239_1547_1_479)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec74239_1547_1_754

theorem ec74239_1547_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_139 P) (ec74239_1547_1_74 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_398 ec74239_1547_1_388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_661 P (ec74239_1547_1_74 P) (ec74239_1547_1_139 P) ec74239_1547_1_398 ec74239_1547_1_388 (ec74239_1547_1_649 P ec74239_1547_1_235 (ec74239_1547_1_74 P) (ec74239_1547_1_590 P) (ec74239_1547_1_680 P)) (ec74239_1547_1_651 P ec74239_1547_1_223 (ec74239_1547_1_139 P) (ec74239_1547_1_582 P) (ec74239_1547_1_684 P))

theorem ec74239_1547_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_398 ec74239_1547_1_388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_761 P (ec74239_1547_1_93 P).2

theorem ec74239_1547_1_763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_127 P) (ec74239_1547_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_359 ec74239_1547_1_434) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_703 P (ec74239_1547_1_651 P ec74239_1547_1_269 (ec74239_1547_1_127 P) (ec74239_1547_1_622 P) (ec74239_1547_1_674 P))

theorem ec74239_1547_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_359 ec74239_1547_1_434) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_763 P (ec74239_1547_1_84 P)

theorem ec74239_1547_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_537 ec74239_1547_1_555) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_537 ec74239_1547_1_555 Bool.false Bool.false (ec74239_1547_1_758 P)

theorem ec74239_1547_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 1023)) ec74239_1547_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_536 Bool.false (nat_lit 1023) (ec74239_1547_1_762 P)

theorem ec74239_1547_1_767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_579 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_343 ec74239_1547_1_579) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_343 ec74239_1547_1_579 Bool.true Bool.false (ec74239_1547_1_759 P)

theorem ec74239_1547_1_768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 26148863)) ec74239_1547_1_535) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_535 Bool.false (nat_lit 26148863) (ec74239_1547_1_764 P)

theorem ec74239_1547_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_317 P) ec74239_1547_1_260) (Nat.add ec74239_1547_1_429 ec74239_1547_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_639 P (ec74239_1547_1_317 P) ec74239_1547_1_260 ec74239_1547_1_429 ec74239_1547_1_333 (ec74239_1547_1_632 P ec74239_1547_1_264 (ec74239_1547_1_317 P) (ec74239_1547_1_617 P) (ec74239_1547_1_673 P)) (ec74239_1547_1_720 P)

theorem ec74239_1547_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_492 P) (Nat.add ec74239_1547_1_161 ec74239_1547_1_204) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1547_1_492 P) ec74239_1547_1_103 ec74239_1547_1_353 ec74239_1547_1_161 ec74239_1547_1_204 (ec74239_1547_1_496 P ec74239_1547_1_53 ec74239_1547_1_120 (nat_lit 5865) (ec74239_1547_1_483 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec74239_1547_1_613 P))) (ec74239_1547_1_494 P ec74239_1547_1_341 ec74239_1547_1_199 (nat_lit 256) (ec74239_1547_1_485 P ec74239_1547_1_38 ec74239_1547_1_341 (ec74239_1547_1_249 P) (ec74239_1547_1_486 P))) ec74239_1547_1_760

theorem ec74239_1547_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_492 P) ec74239_1547_1_279 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_492 P) (Nat.add ec74239_1547_1_271 ec74239_1547_1_279) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_1547_1_492 P) ec74239_1547_1_271 ec74239_1547_1_279 Bool.true Bool.false (ec74239_1547_1_770 P)

theorem ec74239_1547_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_259 P) (ec74239_1547_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_379 ec74239_1547_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_638 P (ec74239_1547_1_241 P) (ec74239_1547_1_259 P) ec74239_1547_1_379 ec74239_1547_1_374 (ec74239_1547_1_634 P ec74239_1547_1_213 (ec74239_1547_1_241 P) (ec74239_1547_1_570 P) (ec74239_1547_1_682 P)) (ec74239_1547_1_632 P ec74239_1547_1_182 (ec74239_1547_1_259 P) (ec74239_1547_1_542 P) (ec74239_1547_1_685 P))

theorem ec74239_1547_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_379 ec74239_1547_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_772 P (ec74239_1547_1_251 P)

theorem ec74239_1547_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_539 ec74239_1547_1_547) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_539 ec74239_1547_1_547 Bool.false Bool.false (ec74239_1547_1_766 P)

theorem ec74239_1547_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_538 ec74239_1547_1_554) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_538 ec74239_1547_1_554 Bool.false Bool.false (ec74239_1547_1_768 P)

theorem ec74239_1547_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 49257369305087999)) ec74239_1547_1_521) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_521 Bool.false (nat_lit 49257369305087999) (ec74239_1547_1_773 P)

theorem ec74239_1547_1_777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_49 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_346 ec74239_1547_1_391) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_638 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_49 P) ec74239_1547_1_346 ec74239_1547_1_391 (ec74239_1547_1_634 P ec74239_1547_1_70 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1547_1_471 P) (ec74239_1547_1_693 P)) (ec74239_1547_1_632 P ec74239_1547_1_226 (ec74239_1547_1_49 P) (ec74239_1547_1_588 P) (ec74239_1547_1_681 P))

theorem ec74239_1547_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_346 ec74239_1547_1_391) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_777 P (ec74239_1547_1_28 P)

theorem ec74239_1547_1_779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 751607807999)) ec74239_1547_1_517) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_517 Bool.false (nat_lit 751607807999) (ec74239_1547_1_778 P)

theorem ec74239_1547_1_780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_492 P) (Nat.add ec74239_1547_1_271 ec74239_1547_1_279) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_771 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_1547_1_492 P) ec74239_1547_1_267 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1547_1_492 P) ec74239_1547_1_341 (ec74239_1547_1_47 P) ec74239_1547_1_189 ec74239_1547_1_145 (ec74239_1547_1_483 P ec74239_1547_1_38 ec74239_1547_1_341 (ec74239_1547_1_249 P) (ec74239_1547_1_486 P)) (ec74239_1547_1_485 P ec74239_1547_1_13 (ec74239_1547_1_47 P) ec74239_1547_1_156 (ec74239_1547_1_596 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec74239_1547_1_328 (ec74239_1547_1_8 P) (ec74239_1547_1_9 P) ec74239_1547_1_670)))

theorem ec74239_1547_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_544 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_519 ec74239_1547_1_544) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_519 ec74239_1547_1_544 Bool.false Bool.false (ec74239_1547_1_779 P)

theorem ec74239_1547_1_782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec74239_1547_1_0 P) (ec74239_1547_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_355 ec74239_1547_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_644 P (ec74239_1547_1_0 P) (ec74239_1547_1_63 P) ec74239_1547_1_355 ec74239_1547_1_363 (ec74239_1547_1_634 P ec74239_1547_1_112 (ec74239_1547_1_0 P) (ec74239_1547_1_497 P) (ec74239_1547_1_691 P)) (ec74239_1547_1_690 P)

theorem ec74239_1547_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_355 ec74239_1547_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_782 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)

theorem ec74239_1547_1_784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 11468624)) ec74239_1547_1_510) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_510 Bool.false (nat_lit 11468624) (ec74239_1547_1_783 P)

theorem ec74239_1547_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_259 P) (ec74239_1547_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_371 ec74239_1547_1_362) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_661 P (ec74239_1547_1_241 P) (ec74239_1547_1_259 P) ec74239_1547_1_371 ec74239_1547_1_362 (ec74239_1547_1_649 P ec74239_1547_1_185 (ec74239_1547_1_241 P) (ec74239_1547_1_546 P) (ec74239_1547_1_689 P)) (ec74239_1547_1_651 P ec74239_1547_1_160 (ec74239_1547_1_259 P) (ec74239_1547_1_488 P) (ec74239_1547_1_692 P))

theorem ec74239_1547_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_371 ec74239_1547_1_362) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_785 P (ec74239_1547_1_251 P)

theorem ec74239_1547_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_1547_1_103 (ec74239_1547_1_67 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_122 (ec74239_1547_1_472 P) (Nat.add ec74239_1547_1_271 ec74239_1547_1_279) ec74239_1547_1_103 (ec74239_1547_1_67 P) ec74239_1547_1_148 (Nat.mul (nat_lit 256) ec74239_1547_1_142) (ec74239_1547_1_494 P ec74239_1547_1_53 ec74239_1547_1_114 (nat_lit 5865) (ec74239_1547_1_485 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec74239_1547_1_613 P))) (ec74239_1547_1_496 P (ec74239_1547_1_47 P) ec74239_1547_1_142 (nat_lit 256) (ec74239_1547_1_483 P ec74239_1547_1_13 (ec74239_1547_1_47 P) ec74239_1547_1_156 (ec74239_1547_1_596 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec74239_1547_1_780 P)

theorem ec74239_1547_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_514 ec74239_1547_1_533) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_514 ec74239_1547_1_533 Bool.false Bool.false (ec74239_1547_1_784 P)

theorem ec74239_1547_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 112308515707551743)) ec74239_1547_1_516) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_516 Bool.false (nat_lit 112308515707551743) (ec74239_1547_1_786 P)

theorem ec74239_1547_1_790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_241 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_383 ec74239_1547_1_313) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_639 P (ec74239_1547_1_241 P) ec74239_1547_1_88 ec74239_1547_1_383 ec74239_1547_1_313 (ec74239_1547_1_686 P) (ec74239_1547_1_726 P)

theorem ec74239_1547_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_1547_1_90 (ec74239_1547_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_319 ec74239_1547_1_383) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_742 P (ec74239_1547_1_686 P)

theorem ec74239_1547_1_792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_449 P) (Nat.add ec74239_1547_1_158 ec74239_1547_1_205) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1547_1_449 P) ec74239_1547_1_103 (ec74239_1547_1_67 P) ec74239_1547_1_158 ec74239_1547_1_205 (ec74239_1547_1_461 P ec74239_1547_1_53 ec74239_1547_1_128 (nat_lit 5865) (ec74239_1547_1_451 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6856544)) (ec74239_1547_1_608 P))) (ec74239_1547_1_459 P (ec74239_1547_1_47 P) ec74239_1547_1_193 (nat_lit 256) (ec74239_1547_1_444 P ec74239_1547_1_34 (ec74239_1547_1_47 P) (ec74239_1547_1_340 P) (ec74239_1547_1_458 P))) (ec74239_1547_1_787 P)

theorem ec74239_1547_1_793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_449 P) (Nat.mul (Nat.succ (nat_lit 279)) ec74239_1547_1_277) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_462 P ec74239_1547_1_277 Bool.true (nat_lit 279) (ec74239_1547_1_792 P)

theorem ec74239_1547_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1547_1_49 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_329 ec74239_1547_1_384) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_733 P (ec74239_1547_1_651 P ec74239_1547_1_210 (ec74239_1547_1_49 P) (ec74239_1547_1_569 P) (ec74239_1547_1_687 P))

theorem ec74239_1547_1_795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_329 ec74239_1547_1_384) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_794 P (ec74239_1547_1_28 P)

theorem ec74239_1547_1_796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_449 P) ec74239_1547_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_449 P) (Nat.add ec74239_1547_1_291 ec74239_1547_1_290) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_1547_1_449 P) ec74239_1547_1_291 ec74239_1547_1_290 Bool.true Bool.false (ec74239_1547_1_793 P)

theorem ec74239_1547_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec74239_1547_1_127 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_317 P) ec74239_1547_1_260) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_417 ec74239_1547_1_528) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_644 P (ec74239_1547_1_127 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_317 P) ec74239_1547_1_260) ec74239_1547_1_417 ec74239_1547_1_528 (ec74239_1547_1_634 P ec74239_1547_1_254 (ec74239_1547_1_127 P) (ec74239_1547_1_611 P) (ec74239_1547_1_675 P)) (ec74239_1547_1_769 P)

theorem ec74239_1547_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_74 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_395 ec74239_1547_1_325) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_660 P (ec74239_1547_1_74 P) ec74239_1547_1_88 ec74239_1547_1_395 ec74239_1547_1_325 (ec74239_1547_1_683 P) (ec74239_1547_1_750 P)

theorem ec74239_1547_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_520 ec74239_1547_1_513) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_520 ec74239_1547_1_513 Bool.false Bool.false (ec74239_1547_1_789 P)

theorem ec74239_1547_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 1713691951103)) ec74239_1547_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_509 Bool.false (nat_lit 1713691951103) (ec74239_1547_1_795 P)

theorem ec74239_1547_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_449 P) (Nat.add ec74239_1547_1_291 ec74239_1547_1_290) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_796 P (ec74239_1547_1_462 P ec74239_1547_1_276 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_1547_1_449 P) (ec74239_1547_1_66 P) (ec74239_1547_1_253 P) ec74239_1547_1_211 ec74239_1547_1_159 (ec74239_1547_1_461 P (ec74239_1547_1_47 P) ec74239_1547_1_187 (nat_lit 280) (ec74239_1547_1_451 P ec74239_1547_1_34 (ec74239_1547_1_47 P) (ec74239_1547_1_340 P) (ec74239_1547_1_458 P))) (ec74239_1547_1_444 P ec74239_1547_1_22 (ec74239_1547_1_253 P) ec74239_1547_1_141 (ec74239_1547_1_580 P)) (ec74239_1547_1_202 P)))

theorem ec74239_1547_1_804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_63 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_363 ec74239_1547_1_313) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_639 P (ec74239_1547_1_63 P) ec74239_1547_1_88 ec74239_1547_1_363 ec74239_1547_1_313 (ec74239_1547_1_690 P) (ec74239_1547_1_726 P)

theorem ec74239_1547_1_806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec74239_1547_1_0 P) (ec74239_1547_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_347 ec74239_1547_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_723 P (ec74239_1547_1_651 P ec74239_1547_1_123 (ec74239_1547_1_63 P) (ec74239_1547_1_440 P) (ec74239_1547_1_694 P))

theorem ec74239_1547_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_347 ec74239_1547_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_806 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)

theorem ec74239_1547_1_808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_0 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_354 ec74239_1547_1_313) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_639 P (ec74239_1547_1_0 P) ec74239_1547_1_88 ec74239_1547_1_354 ec74239_1547_1_313 (ec74239_1547_1_632 P ec74239_1547_1_112 (ec74239_1547_1_0 P) (ec74239_1547_1_497 P) (ec74239_1547_1_691 P)) (ec74239_1547_1_726 P)

theorem ec74239_1547_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_1547_1_102 (ec74239_1547_1_262 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6856544) ec74239_1547_1_79 (ec74239_1547_1_393 P) (Nat.add ec74239_1547_1_291 ec74239_1547_1_290) ec74239_1547_1_102 (ec74239_1547_1_262 P) (Nat.mul (nat_lit 205275) ec74239_1547_1_130) (Nat.mul (nat_lit 32) ec74239_1547_1_150) (ec74239_1547_1_459 P ec74239_1547_1_53 ec74239_1547_1_130 (nat_lit 205275) (ec74239_1547_1_444 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6856544)) (ec74239_1547_1_608 P))) (ec74239_1547_1_461 P (ec74239_1547_1_253 P) ec74239_1547_1_150 (nat_lit 32) (ec74239_1547_1_451 P ec74239_1547_1_22 (ec74239_1547_1_253 P) ec74239_1547_1_141 (ec74239_1547_1_580 P))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec74239_1547_1_803 P)

theorem ec74239_1547_1_810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 26148863)) ec74239_1547_1_502) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_502 Bool.false (nat_lit 26148863) (ec74239_1547_1_807 P)

theorem ec74239_1547_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_1547_1_90 (ec74239_1547_1_241 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_314 ec74239_1547_1_373) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_757 P (ec74239_1547_1_651 P ec74239_1547_1_185 (ec74239_1547_1_241 P) (ec74239_1547_1_546 P) (ec74239_1547_1_689 P))

theorem ec74239_1547_1_812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_250 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_332 ec74239_1547_1_313) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_709 P (ec74239_1547_1_726 P)

theorem ec74239_1547_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_537 ec74239_1547_1_555) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_765 P (ec74239_1547_1_642 P ec74239_1547_1_551 Bool.false (nat_lit 11468799) (ec74239_1547_1_637 P (ec74239_1547_1_252 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec74239_1547_1_47 P)) ec74239_1547_1_466 ec74239_1547_1_411 (ec74239_1547_1_634 P ec74239_1547_1_287 (ec74239_1547_1_252 P) (ec74239_1547_1_624 P) (ec74239_1547_1_633 P)) (ec74239_1547_1_645 P (ec74239_1547_1_47 P) ec74239_1547_1_405 (nat_lit 200) (ec74239_1547_1_632 P ec74239_1547_1_246 (ec74239_1547_1_47 P) (ec74239_1547_1_605 P) (ec74239_1547_1_677 P))) (ec74239_1547_1_200 P).2.1))

theorem ec74239_1547_1_814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.add ec74239_1547_1_197 ec74239_1547_1_237) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_531 P ec74239_1547_1_102 (ec74239_1547_1_262 P) ec74239_1547_1_197 ec74239_1547_1_237 (ec74239_1547_1_527 P ec74239_1547_1_53 ec74239_1547_1_151 (nat_lit 205275) (ec74239_1547_1_525 P (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8295480)) (ec74239_1547_1_647 P))) (ec74239_1547_1_529 P (ec74239_1547_1_253 P) ec74239_1547_1_222 (nat_lit 32) (ec74239_1547_1_522 P ec74239_1547_1_64 (ec74239_1547_1_253 P) ec74239_1547_1_400 (ec74239_1547_1_523 P))) (ec74239_1547_1_809 P)

theorem ec74239_1547_1_815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.mul (Nat.succ (nat_lit 9)) ec74239_1547_1_308) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_530 P ec74239_1547_1_308 Bool.true (nat_lit 9) (ec74239_1547_1_814 P)

theorem ec74239_1547_1_816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) ec74239_1547_1_221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.add ec74239_1547_1_326 ec74239_1547_1_221) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_532 P ec74239_1547_1_326 ec74239_1547_1_221 Bool.true Bool.true (ec74239_1547_1_815 P)

theorem ec74239_1547_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec74239_1547_1_250 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_312 ec74239_1547_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_747 P (ec74239_1547_1_717 P)

theorem ec74239_1547_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_312 ec74239_1547_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_819 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.digit_lower_bound P)

theorem ec74239_1547_1_821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_607 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_598 ec74239_1547_1_607) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_598 ec74239_1547_1_607 Bool.false Bool.true (ec74239_1547_1_813 P)

theorem ec74239_1547_1_823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.add ec74239_1547_1_326 ec74239_1547_1_221) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_816 P (ec74239_1547_1_530 P ec74239_1547_1_190 Bool.true (nat_lit 2038413) (ec74239_1547_1_531 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_53 (nat_lit 0) ec74239_1547_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_1547_1_524 P)) (ec74239_1547_1_665 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec74239_1547_1_824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_0 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_345 ec74239_1547_1_325) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_722 P (ec74239_1547_1_750 P)

theorem ec74239_1547_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 1713691951103)) ec74239_1547_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_475 Bool.false (nat_lit 1713691951103) (ec74239_1547_1_820 P)

theorem ec74239_1547_1_826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1547_1_85 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_63 P) ec74239_1547_1_88) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_467 ec74239_1547_1_500) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_641 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1547_1_85 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_63 P) ec74239_1547_1_88) ec74239_1547_1_467 ec74239_1547_1_500 (ec74239_1547_1_643 P (ec74239_1547_1_85 P) ec74239_1547_1_448 (nat_lit 65536) (ec74239_1547_1_634 P ec74239_1547_1_278 (ec74239_1547_1_85 P) (ec74239_1547_1_620 P) (ec74239_1547_1_669 P))) (ec74239_1547_1_804 P)

theorem ec74239_1547_1_827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_467 ec74239_1547_1_500) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_826 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_1547_1_63 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_1547_1_26 P)).1)

theorem ec74239_1547_1_829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 174)) ec74239_1547_1_567) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_567 Bool.true (nat_lit 174) (ec74239_1547_1_827 P)

theorem ec74239_1547_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_507 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_495 ec74239_1547_1_507) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_495 ec74239_1547_1_507 Bool.false Bool.false (ec74239_1547_1_825 P)

theorem ec74239_1547_1_831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1547_1_127 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_74 P) ec74239_1547_1_88) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_450 ec74239_1547_1_512) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_662 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1547_1_127 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_74 P) ec74239_1547_1_88) ec74239_1547_1_450 ec74239_1547_1_512 (ec74239_1547_1_654 P (ec74239_1547_1_127 P) ec74239_1547_1_435 (nat_lit 65536) (ec74239_1547_1_649 P ec74239_1547_1_269 (ec74239_1547_1_127 P) (ec74239_1547_1_622 P) (ec74239_1547_1_674 P))) (ec74239_1547_1_798 P)

theorem ec74239_1547_1_832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_450 ec74239_1547_1_512) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_831 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_1547_1_74 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_1547_1_74 P) (ec74239_1547_1_83 P)))

theorem ec74239_1547_1_833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1547_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_250 P) ec74239_1547_1_88) (Nat.add ec74239_1547_1_324 ec74239_1547_1_325) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_748 P (ec74239_1547_1_750 P)

theorem ec74239_1547_1_834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_538 ec74239_1547_1_554) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_775 P (ec74239_1547_1_655 P ec74239_1547_1_550 Bool.false (nat_lit 1023) (ec74239_1547_1_657 P (ec74239_1547_1_447 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec74239_1547_1_304 P)) ec74239_1547_1_413 ec74239_1547_1_463 (ec74239_1547_1_649 P ec74239_1547_1_255 (ec74239_1547_1_447 P) (ec74239_1547_1_616 P) (ec74239_1547_1_676 P)) (ec74239_1547_1_659 P (ec74239_1547_1_304 P) ec74239_1547_1_454 (nat_lit 10000) (ec74239_1547_1_651 P ec74239_1547_1_272 (ec74239_1547_1_304 P) (ec74239_1547_1_626 P) (ec74239_1547_1_672 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_1547_1_447 P) (ec74239_1547_1_304 P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_1547_1_232 (ec74239_1547_1_304 P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))))

theorem ec74239_1547_1_836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 398)) ec74239_1547_1_571) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_571 Bool.true (nat_lit 398) (ec74239_1547_1_832 P)

theorem ec74239_1547_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1547_1_253 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_241 P) ec74239_1547_1_88) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_402 ec74239_1547_1_506) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_641 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1547_1_253 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_241 P) ec74239_1547_1_88) ec74239_1547_1_402 ec74239_1547_1_506 (ec74239_1547_1_643 P (ec74239_1547_1_253 P) ec74239_1547_1_394 (nat_lit 65536) (ec74239_1547_1_634 P ec74239_1547_1_233 (ec74239_1547_1_253 P) (ec74239_1547_1_594 P) (ec74239_1547_1_679 P))) (ec74239_1547_1_790 P)

theorem ec74239_1547_1_838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_402 ec74239_1547_1_506) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_837 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_1547_1_241 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec74239_1547_1_8 P) ec74239_1547_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 140))).1)

theorem ec74239_1547_1_839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_602 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_599 ec74239_1547_1_602) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_599 ec74239_1547_1_602 Bool.false Bool.true (ec74239_1547_1_834 P)

theorem ec74239_1547_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 124)) ec74239_1547_1_565) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_565 Bool.true (nat_lit 124) (ec74239_1547_1_838 P)

theorem ec74239_1547_1_841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_539 ec74239_1547_1_547) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_774 P (ec74239_1547_1_734 P)

theorem ec74239_1547_1_842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_566 ec74239_1547_1_586) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_566 ec74239_1547_1_586 Bool.true Bool.false (ec74239_1547_1_840 P)

theorem ec74239_1547_1_843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_524 P) (Nat.add ec74239_1547_1_406 ec74239_1547_1_401) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_532 P ec74239_1547_1_406 ec74239_1547_1_401 Bool.true Bool.true (ec74239_1547_1_532 P ec74239_1547_1_231 ec74239_1547_1_311 Bool.false Bool.true (ec74239_1547_1_530 P ec74239_1547_1_217 Bool.false (nat_lit 319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1547_1_524 P) ec74239_1547_1_100 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1547_1_195 (nat_lit 0) (ec74239_1547_1_525 P ec74239_1547_1_2 ec74239_1547_1_100 ec74239_1547_1_155 (ec74239_1547_1_625 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec74239_1547_1_524 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec74239_1547_1_100 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec74239_1547_1_530 P ec74239_1547_1_294 Bool.true (nat_lit 2047) (ec74239_1547_1_531 P ec74239_1547_1_256 ec74239_1547_1_94 ec74239_1547_1_225 ec74239_1547_1_186 (ec74239_1547_1_527 P ec74239_1547_1_248 ec74239_1547_1_218 (nat_lit 10) (ec74239_1547_1_525 P ec74239_1547_1_45 ec74239_1547_1_248 ec74239_1547_1_261 (ec74239_1547_1_609 P))) (ec74239_1547_1_529 P ec74239_1547_1_53 ec74239_1547_1_169 (nat_lit 7) (ec74239_1547_1_665 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331 (Nat.add ec74239_1547_1_146 ec74239_1547_1_116) ec74239_1547_1_256 ec74239_1547_1_94 (Nat.mul (nat_lit 10) ec74239_1547_1_134) (Nat.mul (nat_lit 7) ec74239_1547_1_69) (ec74239_1547_1_372 ec74239_1547_1_248 ec74239_1547_1_134 (nat_lit 10) (ec74239_1547_1_369 ec74239_1547_1_25 ec74239_1547_1_248 ec74239_1547_1_162 ec74239_1547_1_368)) (ec74239_1547_1_375 ec74239_1547_1_53 ec74239_1547_1_69 (nat_lit 7) (ec74239_1547_1_365 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec74239_1547_1_559)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1547_1_366 ec74239_1547_1_258 ec74239_1547_1_105 ec74239_1547_1_146 ec74239_1547_1_116 (ec74239_1547_1_375 ec74239_1547_1_248 ec74239_1547_1_108 (nat_lit 100) (ec74239_1547_1_365 ec74239_1547_1_25 ec74239_1547_1_248 ec74239_1547_1_162 ec74239_1547_1_368)) (ec74239_1547_1_372 ec74239_1547_1_53 ec74239_1547_1_75 (nat_lit 70) (ec74239_1547_1_369 (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec74239_1547_1_559)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec74239_1547_1_823 P)

theorem ec74239_1547_1_844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec74239_1547_1_76 P) (ec74239_1547_1_176 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_396 ec74239_1547_1_498) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_641 P (ec74239_1547_1_76 P) (ec74239_1547_1_176 P) ec74239_1547_1_396 ec74239_1547_1_498 (ec74239_1547_1_643 P (ec74239_1547_1_49 P) ec74239_1547_1_389 (nat_lit 65536) (ec74239_1547_1_634 P ec74239_1547_1_226 (ec74239_1547_1_49 P) (ec74239_1547_1_588 P) (ec74239_1547_1_681 P))) (ec74239_1547_1_808 P)

theorem ec74239_1547_1_845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_396 ec74239_1547_1_498) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_844 P (ec74239_1547_1_203 P)

theorem ec74239_1547_1_846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 11468624)) ec74239_1547_1_563) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_563 Bool.true (nat_lit 11468624) (ec74239_1547_1_845 P)

theorem ec74239_1547_1_847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_1547_1_302 (ec74239_1547_1_253 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8295480) ec74239_1547_1_115 (ec74239_1547_1_505 P) (Nat.add ec74239_1547_1_406 ec74239_1547_1_401) ec74239_1547_1_302 (ec74239_1547_1_253 P) (Nat.add ec74239_1547_1_192 ec74239_1547_1_224) (ec74239_1547_1_138 ec74239_1547_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_1547_1_524 P) ec74239_1547_1_100 ec74239_1547_1_257 ec74239_1547_1_192 ec74239_1547_1_224 (ec74239_1547_1_522 P ec74239_1547_1_2 ec74239_1547_1_100 ec74239_1547_1_155 (ec74239_1547_1_625 P)) (ec74239_1547_1_529 P ec74239_1547_1_248 ec74239_1547_1_207 (nat_lit 64) (ec74239_1547_1_522 P ec74239_1547_1_45 ec74239_1547_1_248 ec74239_1547_1_261 (ec74239_1547_1_609 P)))) (ec74239_1547_1_525 P ec74239_1547_1_64 (ec74239_1547_1_253 P) ec74239_1547_1_400 (ec74239_1547_1_523 P)) (nat_lit 319) (@Eq.refl.{1} Bool Bool.true) (ec74239_1547_1_843 P)

theorem ec74239_1547_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_519 ec74239_1547_1_544) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_781 P (ec74239_1547_1_746 P)

theorem ec74239_1547_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec74239_1547_1_263 P) (ec74239_1547_1_292 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_382 ec74239_1547_1_476) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_641 P (ec74239_1547_1_263 P) (ec74239_1547_1_292 P) ec74239_1547_1_382 ec74239_1547_1_476 (ec74239_1547_1_643 P (ec74239_1547_1_259 P) ec74239_1547_1_377 (nat_lit 65536) (ec74239_1547_1_634 P ec74239_1547_1_182 (ec74239_1547_1_259 P) (ec74239_1547_1_542 P) (ec74239_1547_1_685 P))) (ec74239_1547_1_812 P)

theorem ec74239_1547_1_850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_382 ec74239_1547_1_476) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_849 P (ec74239_1547_1_473 P)

theorem ec74239_1547_1_851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_1547_1_241 P) ec74239_1547_1_90 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_1547_1_241 P) ec74239_1547_1_90) (ec74239_1547_1_253 P) ec74239_1547_1_302 (ec74239_1547_1_39 (nat_lit 64) (ec74239_1547_1_241 P) ec74239_1547_1_53 ((ec74239_1547_1_201 P).1 (ec74239_1547_1_671 P))) (ec74239_1547_1_847 P)

theorem ec74239_1547_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_1547_1_90 (ec74239_1547_1_241 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec74239_1547_1_241 P) ec74239_1547_1_90 (ec74239_1547_1_851 P)

theorem ec74239_1547_1_853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 751607807999)) ec74239_1547_1_558) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_558 Bool.true (nat_lit 751607807999) (ec74239_1547_1_850 P)

theorem ec74239_1547_1_854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_564 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_560 ec74239_1547_1_564) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_560 ec74239_1547_1_564 Bool.true Bool.true (ec74239_1547_1_853 P)

theorem ec74239_1547_1_855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec74239_1547_1_76 P) (ec74239_1547_1_176 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_390 ec74239_1547_1_489) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_662 P (ec74239_1547_1_76 P) (ec74239_1547_1_176 P) ec74239_1547_1_390 ec74239_1547_1_489 (ec74239_1547_1_654 P (ec74239_1547_1_49 P) ec74239_1547_1_381 (nat_lit 65536) (ec74239_1547_1_649 P ec74239_1547_1_210 (ec74239_1547_1_49 P) (ec74239_1547_1_569 P) (ec74239_1547_1_687 P))) (ec74239_1547_1_824 P)

theorem ec74239_1547_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_390 ec74239_1547_1_489) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_855 P (ec74239_1547_1_203 P)

theorem ec74239_1547_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 26148863)) ec74239_1547_1_561) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_561 Bool.true (nat_lit 26148863) (ec74239_1547_1_856 P)

theorem ec74239_1547_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_572 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_562 ec74239_1547_1_572) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_562 ec74239_1547_1_572 Bool.true Bool.true (ec74239_1547_1_857 P)

theorem ec74239_1547_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_514 ec74239_1547_1_533) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_788 P (ec74239_1547_1_776 P)

theorem ec74239_1547_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec74239_1547_1_263 P) (ec74239_1547_1_292 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_376 ec74239_1547_1_474) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_707 P (ec74239_1547_1_833 P)

theorem ec74239_1547_1_861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_589 ec74239_1547_1_593) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_589 ec74239_1547_1_593 Bool.false Bool.false (ec74239_1547_1_859 P)

theorem ec74239_1547_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_376 ec74239_1547_1_474) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_860 P (ec74239_1547_1_473 P)

theorem ec74239_1547_1_863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 1713691951103)) ec74239_1547_1_552) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_552 Bool.true (nat_lit 1713691951103) (ec74239_1547_1_862 P)

theorem ec74239_1547_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_566 ec74239_1547_1_586) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_842 P (ec74239_1547_1_710 P)

theorem ec74239_1547_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_604 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_618 ec74239_1547_1_604) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_618 ec74239_1547_1_604 Bool.true Bool.true (ec74239_1547_1_865 P)

theorem ec74239_1547_1_868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_520 ec74239_1547_1_513) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_799 P (ec74239_1547_1_802 P)

theorem ec74239_1547_1_869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_597 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_585 ec74239_1547_1_597) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_585 ec74239_1547_1_597 Bool.false Bool.false (ec74239_1547_1_868 P)

theorem ec74239_1547_1_871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_495 ec74239_1547_1_507) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_830 P (ec74239_1547_1_810 P)

theorem ec74239_1547_1_872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_548 ec74239_1547_1_556) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_711 P (ec74239_1547_1_863 P)

theorem ec74239_1547_1_873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_319 ec74239_1547_1_383) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_791 P (ec74239_1547_1_852 P)

theorem ec74239_1547_1_874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.mul (Nat.succ (nat_lit 49257369305087874)) ec74239_1547_1_504) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_642 P ec74239_1547_1_504 Bool.true (nat_lit 49257369305087874) (ec74239_1547_1_873 P)

theorem ec74239_1547_1_875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_511 ec74239_1547_1_575) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_511 ec74239_1547_1_575 Bool.true Bool.false (ec74239_1547_1_874 P)

theorem ec74239_1547_1_876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_314 ec74239_1547_1_373) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_811 P (ec74239_1547_1_852 P)

theorem ec74239_1547_1_877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.mul (Nat.succ (nat_lit 112308515707551743)) ec74239_1547_1_503) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_655 P ec74239_1547_1_503 Bool.true (nat_lit 112308515707551743) (ec74239_1547_1_876 P)

theorem ec74239_1547_1_878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_562 ec74239_1547_1_572) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_858 P (ec74239_1547_1_836 P)

theorem ec74239_1547_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_343 ec74239_1547_1_579) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_767 P (ec74239_1547_1_871 P)

theorem ec74239_1547_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_592 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_610 ec74239_1547_1_592) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_610 ec74239_1547_1_592 Bool.true Bool.true (ec74239_1547_1_878 P)

theorem ec74239_1547_1_881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_560 ec74239_1547_1_564) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_854 P (ec74239_1547_1_846 P)

theorem ec74239_1547_1_882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_591 ec74239_1547_1_623) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_591 ec74239_1547_1_623 Bool.true Bool.false (ec74239_1547_1_879 P)

theorem ec74239_1547_1_883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_589 ec74239_1547_1_593) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_861 P (ec74239_1547_1_848 P)

theorem ec74239_1547_1_884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_585 ec74239_1547_1_597) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_869 P (ec74239_1547_1_841 P)

theorem ec74239_1547_1_885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_599 ec74239_1547_1_602) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_839 P (ec74239_1547_1_872 P)

theorem ec74239_1547_1_886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_630 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_627 ec74239_1547_1_630) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_627 ec74239_1547_1_630 Bool.true Bool.true (ec74239_1547_1_885 P)

theorem ec74239_1547_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_598 ec74239_1547_1_607) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_821 P (ec74239_1547_1_881 P)

theorem ec74239_1547_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) ec74239_1547_1_663 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_636 P) (Nat.add ec74239_1547_1_629 ec74239_1547_1_663) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_640 P ec74239_1547_1_629 ec74239_1547_1_663 Bool.true Bool.true (ec74239_1547_1_888 P)

theorem ec74239_1547_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_591 ec74239_1547_1_623) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_882 P (ec74239_1547_1_884 P)

theorem ec74239_1547_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) ec74239_1547_1_667 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1547_1_650 P) (Nat.add ec74239_1547_1_664 ec74239_1547_1_667) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_656 P ec74239_1547_1_664 ec74239_1547_1_667 Bool.true Bool.true (ec74239_1547_1_891 P)

theorem ec74239_1830_1_16 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1830_1_2 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_1830_1_2 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1830_1_2 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_1830_1_2 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_1830_1_2 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1830_1_2 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1830_1_2 P) → @LE.le.{0} Real Real.instLE (ec74239_1830_1_2 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_1830_1_2 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec74239_1830_1_2 P)

@[reducible] noncomputable def ec74239_1830_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1830_1_11

@[reducible] noncomputable def ec74239_1830_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1830_1_11

@[reducible] noncomputable def ec74239_1830_1_22 :
    Nat :=
  ec74239_1830_1_19 (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_23 :
    Nat :=
  ec74239_1830_1_20 (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_26 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1830_1_23

@[reducible] noncomputable def ec74239_1830_1_28 :
    Nat :=
  ec74239_1830_1_20 ec74239_1830_1_3

@[reducible] noncomputable def ec74239_1830_1_29 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec74239_1830_1_22

@[reducible] noncomputable def ec74239_1830_1_34 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec74239_1830_1_26

@[reducible] noncomputable def ec74239_1830_1_41 :
    Nat :=
  Nat.add ec74239_1830_1_29 ec74239_1830_1_28

theorem ec74239_1830_1_44 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_1830_1_43 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_1830_1_43 P))) (ec74239_1830_1_43 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_1830_1_43 P)

theorem ec74239_1830_1_48 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_1830_1_43 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_1830_1_44 P).1

@[reducible] noncomputable def ec74239_1830_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1830_1_55

@[reducible] noncomputable def ec74239_1830_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1830_1_55

@[reducible] noncomputable def ec74239_1830_1_59 :
    Nat :=
  ec74239_1830_1_57 (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_60 :
    Nat :=
  ec74239_1830_1_58 (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_61 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_1

@[reducible] noncomputable def ec74239_1830_1_62 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec74239_1830_1_59

@[reducible] noncomputable def ec74239_1830_1_63 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_1

@[reducible] noncomputable def ec74239_1830_1_64 :
    Nat :=
  Nat.mul (nat_lit 69) ec74239_1830_1_60

@[reducible] noncomputable def ec74239_1830_1_65 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1830_1_59

@[reducible] noncomputable def ec74239_1830_1_66 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_17

@[reducible] noncomputable def ec74239_1830_1_67 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_1830_1_61

@[reducible] noncomputable def ec74239_1830_1_68 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_17

@[reducible] noncomputable def ec74239_1830_1_69 :
    Nat :=
  Nat.mul (nat_lit 594) ec74239_1830_1_63

@[reducible] noncomputable def ec74239_1830_1_70 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26838256060)) ec74239_1830_1_65

@[reducible] noncomputable def ec74239_1830_1_72 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_24

@[reducible] noncomputable def ec74239_1830_1_73 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_24

@[reducible] noncomputable def ec74239_1830_1_76 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_27

@[reducible] noncomputable def ec74239_1830_1_77 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_27

@[reducible] noncomputable def ec74239_1830_1_78 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_30

@[reducible] noncomputable def ec74239_1830_1_79 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_30

@[reducible] noncomputable def ec74239_1830_1_80 :
    Nat :=
  Nat.mul (nat_lit 300) ec74239_1830_1_78

@[reducible] noncomputable def ec74239_1830_1_81 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_35

@[reducible] noncomputable def ec74239_1830_1_82 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_35

@[reducible] noncomputable def ec74239_1830_1_83 :
    Nat :=
  Nat.mul (nat_lit 280) ec74239_1830_1_79

@[reducible] noncomputable def ec74239_1830_1_84 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_37

@[reducible] noncomputable def ec74239_1830_1_85 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_1830_1_82

@[reducible] noncomputable def ec74239_1830_1_86 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_37

@[reducible] noncomputable def ec74239_1830_1_87 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_38

@[reducible] noncomputable def ec74239_1830_1_88 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_38

theorem ec74239_1830_1_89 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_1830_1_45 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1830_1_48 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.digit_lower_bound P)

@[reducible] noncomputable def ec74239_1830_1_90 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_40

@[reducible] noncomputable def ec74239_1830_1_91 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_40

@[reducible] noncomputable def ec74239_1830_1_92 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_47

@[reducible] noncomputable def ec74239_1830_1_93 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_47

@[reducible] noncomputable def ec74239_1830_1_95 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_51

@[reducible] noncomputable def ec74239_1830_1_96 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_51

@[reducible] noncomputable def ec74239_1830_1_97 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_53

@[reducible] noncomputable def ec74239_1830_1_98 :
    Nat :=
  Nat.mul (nat_lit 10) ec74239_1830_1_95

@[reducible] noncomputable def ec74239_1830_1_99 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_53

@[reducible] noncomputable def ec74239_1830_1_100 :
    Nat :=
  ec74239_1830_1_57 ec74239_1830_1_54

@[reducible] noncomputable def ec74239_1830_1_101 :
    Nat :=
  ec74239_1830_1_58 ec74239_1830_1_54

theorem ec74239_1830_1_102 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1830_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94

theorem ec74239_1830_1_103 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1830_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94

theorem ec74239_1830_1_104 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94 ec74239_1830_1_11 ec74239_1830_1_94 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94

@[reducible] noncomputable def ec74239_1830_1_106 :
    Nat :=
  Nat.mul (nat_lit 10) ec74239_1830_1_101

@[reducible] noncomputable def ec74239_1830_1_107 :
    Nat :=
  Nat.mul (nat_lit 256) ec74239_1830_1_100

@[reducible] noncomputable def ec74239_1830_1_109 :
    Nat :=
  Nat.add ec74239_1830_1_64 ec74239_1830_1_67

@[reducible] noncomputable def ec74239_1830_1_110 :
    Nat :=
  Nat.add ec74239_1830_1_73 ec74239_1830_1_62

@[reducible] noncomputable def ec74239_1830_1_111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 389932824)) ec74239_1830_1_109

@[reducible] noncomputable def ec74239_1830_1_112 :
    Nat :=
  Nat.add ec74239_1830_1_72 ec74239_1830_1_68

@[reducible] noncomputable def ec74239_1830_1_113 :
    Nat :=
  ec74239_1830_1_4 ec74239_1830_1_112

@[reducible] noncomputable def ec74239_1830_1_114 :
    Nat :=
  Nat.add ec74239_1830_1_77 ec74239_1830_1_80

@[reducible] noncomputable def ec74239_1830_1_115 :
    Nat :=
  Nat.add ec74239_1830_1_66 ec74239_1830_1_87

@[reducible] noncomputable def ec74239_1830_1_116 :
    Nat :=
  ec74239_1830_1_4 ec74239_1830_1_115

@[reducible] noncomputable def ec74239_1830_1_117 :
    Nat :=
  ec74239_1830_1_4 ec74239_1830_1_114

@[reducible] noncomputable def ec74239_1830_1_118 :
    Nat :=
  Nat.add ec74239_1830_1_86 ec74239_1830_1_78

@[reducible] noncomputable def ec74239_1830_1_119 :
    Nat :=
  Nat.add ec74239_1830_1_83 ec74239_1830_1_81

@[reducible] noncomputable def ec74239_1830_1_120 :
    Nat :=
  Nat.add ec74239_1830_1_63 ec74239_1830_1_96

@[reducible] noncomputable def ec74239_1830_1_121 :
    Nat :=
  Nat.add ec74239_1830_1_90 ec74239_1830_1_76

@[reducible] noncomputable def ec74239_1830_1_122 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11743859199)) ec74239_1830_1_120

@[reducible] noncomputable def ec74239_1830_1_123 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4194303)) ec74239_1830_1_119

@[reducible] noncomputable def ec74239_1830_1_124 :
    Nat :=
  ec74239_1830_1_0 ec74239_1830_1_118

@[reducible] noncomputable def ec74239_1830_1_125 :
    Nat :=
  ec74239_1830_1_4 ec74239_1830_1_121

@[reducible] noncomputable def ec74239_1830_1_126 :
    Nat :=
  Nat.add ec74239_1830_1_69 ec74239_1830_1_107

@[reducible] noncomputable def ec74239_1830_1_128 :
    Nat :=
  Nat.add ec74239_1830_1_92 ec74239_1830_1_84

@[reducible] noncomputable def ec74239_1830_1_129 :
    Nat :=
  Nat.add ec74239_1830_1_88 ec74239_1830_1_91

@[reducible] noncomputable def ec74239_1830_1_130 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 45874449)) ec74239_1830_1_126

@[reducible] noncomputable def ec74239_1830_1_131 :
    Nat :=
  ec74239_1830_1_0 ec74239_1830_1_128

@[reducible] noncomputable def ec74239_1830_1_132 :
    Nat :=
  ec74239_1830_1_4 ec74239_1830_1_129

@[reducible] noncomputable def ec74239_1830_1_133 :
    Nat :=
  Nat.add ec74239_1830_1_70 ec74239_1830_1_111

@[reducible] noncomputable def ec74239_1830_1_134 :
    Nat :=
  Nat.add ec74239_1830_1_98 ec74239_1830_1_99

@[reducible] noncomputable def ec74239_1830_1_135 :
    Nat :=
  Nat.add ec74239_1830_1_106 ec74239_1830_1_97

@[reducible] noncomputable def ec74239_1830_1_136 :
    Nat :=
  Nat.add ec74239_1830_1_85 ec74239_1830_1_110

@[reducible] noncomputable def ec74239_1830_1_137 :
    Nat :=
  ec74239_1830_1_0 ec74239_1830_1_135

@[reducible] noncomputable def ec74239_1830_1_138 :
    Nat :=
  ec74239_1830_1_4 ec74239_1830_1_136

@[reducible] noncomputable def ec74239_1830_1_141 :
    Nat :=
  Nat.add ec74239_1830_1_134 ec74239_1830_1_93

@[reducible] noncomputable def ec74239_1830_1_142 :
    Nat :=
  Nat.add ec74239_1830_1_113 ec74239_1830_1_117

@[reducible] noncomputable def ec74239_1830_1_143 :
    Nat :=
  ec74239_1830_1_0 ec74239_1830_1_141

theorem ec74239_1830_1_144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94 ec74239_1830_1_3 ec74239_1830_1_32 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94 ec74239_1830_1_3 ec74239_1830_1_71 ec74239_1830_1_32 ec74239_1830_1_104

@[reducible] noncomputable def ec74239_1830_1_145 :
    Nat :=
  Nat.add ec74239_1830_1_124 ec74239_1830_1_116

@[reducible] noncomputable def ec74239_1830_1_147 :
    Nat :=
  Nat.add ec74239_1830_1_123 ec74239_1830_1_131

@[reducible] noncomputable def ec74239_1830_1_148 :
    Nat :=
  Nat.add ec74239_1830_1_125 ec74239_1830_1_133

@[reducible] noncomputable def ec74239_1830_1_149 :
    Nat :=
  Nat.add ec74239_1830_1_137 ec74239_1830_1_130

@[reducible] noncomputable def ec74239_1830_1_150 :
    Nat :=
  Nat.add ec74239_1830_1_138 ec74239_1830_1_132

@[reducible] noncomputable def ec74239_1830_1_152 :
    Nat :=
  Nat.add ec74239_1830_1_143 ec74239_1830_1_122

@[reducible] noncomputable def ec74239_1830_1_157 :
    Nat :=
  Nat.add ec74239_1830_1_142 ec74239_1830_1_147

@[reducible] noncomputable def ec74239_1830_1_159 :
    Nat :=
  Nat.add ec74239_1830_1_145 ec74239_1830_1_150

theorem ec74239_1830_1_161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_55 (ec74239_1830_1_160 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)

theorem ec74239_1830_1_162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1830_1_55 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)

theorem ec74239_1830_1_163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)

theorem ec74239_1830_1_165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 376352493316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 376352493316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 376352493316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1830_1_55 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)

theorem ec74239_1830_1_166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_1830_1_164 P)

theorem ec74239_1830_1_167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_1830_1_164 P)

theorem ec74239_1830_1_168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_1830_1_164 P)

theorem ec74239_1830_1_169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_1830_1_164 P)

theorem ec74239_1830_1_170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1830_1_164 P)

theorem ec74239_1830_1_171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_1830_1_164 P)

theorem ec74239_1830_1_172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1830_1_164 P)

@[reducible] noncomputable def ec74239_1830_1_173 :
    Nat :=
  Nat.add ec74239_1830_1_152 ec74239_1830_1_149

@[reducible] noncomputable def ec74239_1830_1_174 :
    Nat :=
  Nat.add ec74239_1830_1_148 ec74239_1830_1_157

@[reducible] noncomputable def ec74239_1830_1_175 :
    Nat :=
  Nat.add ec74239_1830_1_173 ec74239_1830_1_159

theorem ec74239_1830_1_176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_54 (ec74239_1830_1_158 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_54 ec74239_1830_1_10 (ec74239_1830_1_158 P) (ec74239_1830_1_161 P)

theorem ec74239_1830_1_177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_53 (ec74239_1830_1_156 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_53 ec74239_1830_1_6 (ec74239_1830_1_156 P) (ec74239_1830_1_176 P)

theorem ec74239_1830_1_178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_51 (ec74239_1830_1_155 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_51 ec74239_1830_1_8 (ec74239_1830_1_155 P) (ec74239_1830_1_177 P)

theorem ec74239_1830_1_179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_47 (ec74239_1830_1_154 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_47 ec74239_1830_1_9 (ec74239_1830_1_154 P) (ec74239_1830_1_178 P)

theorem ec74239_1830_1_180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_40 (ec74239_1830_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_40 (ec74239_1830_1_5 P) (ec74239_1830_1_153 P) (ec74239_1830_1_179 P)

theorem ec74239_1830_1_181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_38 (ec74239_1830_1_151 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_38 (ec74239_1830_1_7 P) (ec74239_1830_1_151 P) (ec74239_1830_1_180 P)

theorem ec74239_1830_1_182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_37 (ec74239_1830_1_146 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_37 ec74239_1830_1_75 (ec74239_1830_1_146 P) (ec74239_1830_1_181 P)

theorem ec74239_1830_1_183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_35 (ec74239_1830_1_140 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_35 (ec74239_1830_1_50 P) (ec74239_1830_1_140 P) (ec74239_1830_1_182 P)

theorem ec74239_1830_1_184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)) (ec74239_1830_1_12 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1830_1_55 ec74239_1830_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_165 P ec74239_1830_1_30 (ec74239_1830_1_12 P) (ec74239_1830_1_139 P) (ec74239_1830_1_183 P)

theorem ec74239_1830_1_185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_30 (ec74239_1830_1_139 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_30 (ec74239_1830_1_12 P) (ec74239_1830_1_139 P) (ec74239_1830_1_183 P)

theorem ec74239_1830_1_186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_27 (ec74239_1830_1_127 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_27 (ec74239_1830_1_49 P) (ec74239_1830_1_127 P) (ec74239_1830_1_185 P)

theorem ec74239_1830_1_187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_24 (ec74239_1830_1_108 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_24 (ec74239_1830_1_43 P) (ec74239_1830_1_108 P) (ec74239_1830_1_186 P)

theorem ec74239_1830_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_17 ec74239_1830_1_74 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_17 (ec74239_1830_1_52 P) ec74239_1830_1_74 (ec74239_1830_1_187 P)

theorem ec74239_1830_1_189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_1830_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1830_1_55 ec74239_1830_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_162 P ec74239_1830_1_1 ec74239_1830_1_46 ec74239_1830_1_31 (ec74239_1830_1_188 P)

theorem ec74239_1830_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) ec74239_1830_1_1 ec74239_1830_1_31 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_163 P ec74239_1830_1_1 ec74239_1830_1_46 ec74239_1830_1_31 (ec74239_1830_1_188 P)

theorem ec74239_1830_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P)) ec74239_1830_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1830_1_55 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_165 P (nat_lit 1) ec74239_1830_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 376352493316)) (ec74239_1830_1_190 P)

theorem ec74239_1830_1_192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_1830_1_10) ec74239_1830_1_107 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_1830_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_1830_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_69 ec74239_1830_1_107) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_172 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_1830_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_1830_1_10) ec74239_1830_1_69 ec74239_1830_1_107 (ec74239_1830_1_171 P ec74239_1830_1_46 ec74239_1830_1_63 (nat_lit 594) (ec74239_1830_1_189 P))

theorem ec74239_1830_1_193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec74239_1830_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_1830_1_18 ec74239_1830_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_134 ec74239_1830_1_93) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_168 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_1830_1_18 ec74239_1830_1_6) ec74239_1830_1_9 ec74239_1830_1_134 ec74239_1830_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec74239_1830_1_164 P) ec74239_1830_1_18 ec74239_1830_1_6 ec74239_1830_1_98 ec74239_1830_1_99 (ec74239_1830_1_171 P ec74239_1830_1_8 ec74239_1830_1_95 (nat_lit 10) (ec74239_1830_1_162 P ec74239_1830_1_51 ec74239_1830_1_8 (ec74239_1830_1_155 P) (ec74239_1830_1_177 P))) (ec74239_1830_1_162 P ec74239_1830_1_53 ec74239_1830_1_6 (ec74239_1830_1_156 P) (ec74239_1830_1_176 P))) (ec74239_1830_1_165 P ec74239_1830_1_47 ec74239_1830_1_9 (ec74239_1830_1_154 P) (ec74239_1830_1_178 P))

theorem ec74239_1830_1_194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_134 ec74239_1830_1_93) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_193 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec74239_1830_1_195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1830_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add (nat_lit 0) ec74239_1830_1_59) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_170 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1830_1_21 (nat_lit 0) ec74239_1830_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_1830_1_164 P)) (ec74239_1830_1_191 P)

theorem ec74239_1830_1_196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add (nat_lit 0) ec74239_1830_1_59) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_195 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec74239_1830_1_197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_1830_1_46) ec74239_1830_1_67 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_1830_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_1830_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_64 ec74239_1830_1_67) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_170 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_1830_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_1830_1_46) ec74239_1830_1_64 ec74239_1830_1_67 (ec74239_1830_1_171 P ec74239_1830_1_21 ec74239_1830_1_60 (nat_lit 69) (ec74239_1830_1_162 P (nat_lit 1) ec74239_1830_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 376352493316)) (ec74239_1830_1_190 P)))

theorem ec74239_1830_1_198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 1174385919)) ec74239_1830_1_128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_128 Bool.false (nat_lit 1174385919) (ec74239_1830_1_168 P ec74239_1830_1_9 ec74239_1830_1_75 ec74239_1830_1_92 ec74239_1830_1_84 (ec74239_1830_1_162 P ec74239_1830_1_47 ec74239_1830_1_9 (ec74239_1830_1_154 P) (ec74239_1830_1_178 P)) (ec74239_1830_1_165 P ec74239_1830_1_37 ec74239_1830_1_75 (ec74239_1830_1_146 P) (ec74239_1830_1_181 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec74239_1830_1_71 Bool.false (nat_lit 10000000000) (nat_lit 1) ec74239_1830_1_56))

theorem ec74239_1830_1_199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 63)) ec74239_1830_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_129 Bool.false (nat_lit 63) (ec74239_1830_1_172 P (ec74239_1830_1_7 P) (ec74239_1830_1_5 P) ec74239_1830_1_88 ec74239_1830_1_91 (ec74239_1830_1_162 P ec74239_1830_1_38 (ec74239_1830_1_7 P) (ec74239_1830_1_151 P) (ec74239_1830_1_180 P)) (ec74239_1830_1_165 P ec74239_1830_1_40 (ec74239_1830_1_5 P) (ec74239_1830_1_153 P) (ec74239_1830_1_179 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.K_le P) (ec74239_1830_1_89 P)))

theorem ec74239_1830_1_200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 26838256060)) ec74239_1830_1_65) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_65 Bool.true (nat_lit 26838256060) (ec74239_1830_1_196 P)

theorem ec74239_1830_1_201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 1174385919)) ec74239_1830_1_141) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_141 Bool.false (nat_lit 1174385919) (ec74239_1830_1_194 P)

theorem ec74239_1830_1_202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_70 ec74239_1830_1_111) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_70 ec74239_1830_1_111 Bool.true Bool.true (ec74239_1830_1_200 P)

theorem ec74239_1830_1_203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_122 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_143 ec74239_1830_1_122) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_143 ec74239_1830_1_122 Bool.false Bool.false (ec74239_1830_1_201 P)

theorem ec74239_1830_1_204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_1830_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_1830_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_69 ec74239_1830_1_107) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_192 P (ec74239_1830_1_166 P ec74239_1830_1_10 ec74239_1830_1_100 (nat_lit 256) (ec74239_1830_1_165 P ec74239_1830_1_54 ec74239_1830_1_10 (ec74239_1830_1_158 P) (ec74239_1830_1_161 P)))

theorem ec74239_1830_1_205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_69 ec74239_1830_1_107) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_204 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec74239_1830_1_206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 45874449)) ec74239_1830_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_126 Bool.false (nat_lit 45874449) (ec74239_1830_1_205 P)

theorem ec74239_1830_1_207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec74239_1830_1_5 P) (ec74239_1830_1_49 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_90 ec74239_1830_1_76) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_170 P (ec74239_1830_1_5 P) (ec74239_1830_1_49 P) ec74239_1830_1_90 ec74239_1830_1_76 (ec74239_1830_1_162 P ec74239_1830_1_40 (ec74239_1830_1_5 P) (ec74239_1830_1_153 P) (ec74239_1830_1_179 P)) (ec74239_1830_1_165 P ec74239_1830_1_27 (ec74239_1830_1_49 P) (ec74239_1830_1_127 P) (ec74239_1830_1_185 P))

theorem ec74239_1830_1_208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec74239_1830_1_8 ec74239_1830_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_63 ec74239_1830_1_96) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_168 P ec74239_1830_1_46 ec74239_1830_1_8 ec74239_1830_1_63 ec74239_1830_1_96 (ec74239_1830_1_189 P) (ec74239_1830_1_165 P ec74239_1830_1_51 ec74239_1830_1_8 (ec74239_1830_1_155 P) (ec74239_1830_1_177 P))

theorem ec74239_1830_1_209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_63 ec74239_1830_1_96) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_208 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec74239_1830_1_210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 11743859199)) ec74239_1830_1_120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_120 Bool.false (nat_lit 11743859199) (ec74239_1830_1_209 P)

theorem ec74239_1830_1_211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec74239_1830_1_75 (ec74239_1830_1_12 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_86 ec74239_1830_1_78) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_172 P ec74239_1830_1_75 (ec74239_1830_1_12 P) ec74239_1830_1_86 ec74239_1830_1_78 (ec74239_1830_1_162 P ec74239_1830_1_37 ec74239_1830_1_75 (ec74239_1830_1_146 P) (ec74239_1830_1_181 P)) (ec74239_1830_1_184 P)

theorem ec74239_1830_1_212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec74239_1830_1_52 P) (ec74239_1830_1_7 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_66 ec74239_1830_1_87) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_172 P (ec74239_1830_1_52 P) (ec74239_1830_1_7 P) ec74239_1830_1_66 ec74239_1830_1_87 (ec74239_1830_1_162 P ec74239_1830_1_17 (ec74239_1830_1_52 P) ec74239_1830_1_74 (ec74239_1830_1_187 P)) (ec74239_1830_1_165 P ec74239_1830_1_38 (ec74239_1830_1_7 P) (ec74239_1830_1_151 P) (ec74239_1830_1_180 P))

theorem ec74239_1830_1_213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_66 ec74239_1830_1_87) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_212 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_1830_1_45 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.digit_lower_bound P) (ec74239_1830_1_48 P))

theorem ec74239_1830_1_214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1830_1_50 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec74239_1830_1_12 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_83 ec74239_1830_1_81) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_168 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec74239_1830_1_12 P)) (ec74239_1830_1_50 P) ec74239_1830_1_83 ec74239_1830_1_81 (ec74239_1830_1_171 P (ec74239_1830_1_12 P) ec74239_1830_1_79 (nat_lit 280) (ec74239_1830_1_162 P ec74239_1830_1_30 (ec74239_1830_1_12 P) (ec74239_1830_1_139 P) (ec74239_1830_1_183 P))) (ec74239_1830_1_165 P ec74239_1830_1_35 (ec74239_1830_1_50 P) (ec74239_1830_1_140 P) (ec74239_1830_1_182 P))

theorem ec74239_1830_1_215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_83 ec74239_1830_1_81) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_214 P (ec74239_1830_1_16 P ec74239_1830_1_15 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec74239_1830_1_216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 63)) ec74239_1830_1_115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_115 Bool.false (nat_lit 63) (ec74239_1830_1_213 P)

theorem ec74239_1830_1_217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_86 ec74239_1830_1_78) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_211 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec74239_1830_1_71 (ec74239_1830_1_2 P) (OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec74239_1830_1_11 ec74239_1830_1_94 (Nat.add ec74239_1830_1_34 ec74239_1830_1_41) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1830_1_71 (nat_lit 0) (ec74239_1830_1_19 ec74239_1830_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec74239_1830_1_105) (ec74239_1830_1_103 ec74239_1830_1_3 ec74239_1830_1_71 ec74239_1830_1_32 ec74239_1830_1_104) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_1830_1_105 ec74239_1830_1_34 ec74239_1830_1_41 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_1830_1_105 ec74239_1830_1_26 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1830_1_105 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1830_1_21 (nat_lit 0) ec74239_1830_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec74239_1830_1_105) (ec74239_1830_1_102 (nat_lit 1) ec74239_1830_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec74239_1830_1_144) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_1830_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec74239_1830_1_21) ec74239_1830_1_71 ec74239_1830_1_29 ec74239_1830_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1830_1_105 ec74239_1830_1_21 ec74239_1830_1_22 (nat_lit 10000000000) (ec74239_1830_1_103 (nat_lit 1) ec74239_1830_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec74239_1830_1_144)) (ec74239_1830_1_102 ec74239_1830_1_3 ec74239_1830_1_71 ec74239_1830_1_32 ec74239_1830_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec74239_1830_1_71 ec74239_1830_1_21 Bool.false (nat_lit 10000000000) (nat_lit 0) ec74239_1830_1_56)))))

theorem ec74239_1830_1_218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 4194303)) ec74239_1830_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_119 Bool.false (nat_lit 4194303) (ec74239_1830_1_215 P)

theorem ec74239_1830_1_219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 1174385919)) ec74239_1830_1_118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_118 Bool.false (nat_lit 1174385919) (ec74239_1830_1_217 P)

theorem ec74239_1830_1_220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1830_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_1830_1_12 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_77 ec74239_1830_1_80) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_1830_1_164 P) (ec74239_1830_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_1830_1_12 P)) ec74239_1830_1_77 ec74239_1830_1_80 (ec74239_1830_1_162 P ec74239_1830_1_27 (ec74239_1830_1_49 P) (ec74239_1830_1_127 P) (ec74239_1830_1_185 P)) (ec74239_1830_1_166 P (ec74239_1830_1_12 P) ec74239_1830_1_78 (nat_lit 300) (ec74239_1830_1_184 P))

theorem ec74239_1830_1_221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_77 ec74239_1830_1_80) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_220 P (ec74239_1830_1_16 P ec74239_1830_1_13 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec74239_1830_1_222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_123 ec74239_1830_1_131) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_123 ec74239_1830_1_131 Bool.false Bool.false (ec74239_1830_1_218 P)

theorem ec74239_1830_1_223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_116 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_124 ec74239_1830_1_116) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_124 ec74239_1830_1_116 Bool.false Bool.false (ec74239_1830_1_219 P)

theorem ec74239_1830_1_224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 63)) ec74239_1830_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_114 Bool.false (nat_lit 63) (ec74239_1830_1_221 P)

theorem ec74239_1830_1_225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_1830_1_52 P) (ec74239_1830_1_43 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_72 ec74239_1830_1_68) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_168 P (ec74239_1830_1_43 P) (ec74239_1830_1_52 P) ec74239_1830_1_72 ec74239_1830_1_68 (ec74239_1830_1_162 P ec74239_1830_1_24 (ec74239_1830_1_43 P) (ec74239_1830_1_108 P) (ec74239_1830_1_186 P)) (ec74239_1830_1_165 P ec74239_1830_1_17 (ec74239_1830_1_52 P) ec74239_1830_1_74 (ec74239_1830_1_187 P))

theorem ec74239_1830_1_226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_72 ec74239_1830_1_68) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_225 P (ec74239_1830_1_44 P).2

theorem ec74239_1830_1_227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 63)) ec74239_1830_1_112) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_112 Bool.false (nat_lit 63) (ec74239_1830_1_226 P)

theorem ec74239_1830_1_228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_137 ec74239_1830_1_130) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_137 ec74239_1830_1_130 Bool.false Bool.false (ec74239_1830_1_167 P ec74239_1830_1_135 Bool.false (nat_lit 1174385919) (ec74239_1830_1_168 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1830_1_10) ec74239_1830_1_6 ec74239_1830_1_106 ec74239_1830_1_97 (ec74239_1830_1_171 P ec74239_1830_1_10 ec74239_1830_1_101 (nat_lit 10) (ec74239_1830_1_162 P ec74239_1830_1_54 ec74239_1830_1_10 (ec74239_1830_1_158 P) (ec74239_1830_1_161 P))) (ec74239_1830_1_165 P ec74239_1830_1_53 ec74239_1830_1_6 (ec74239_1830_1_156 P) (ec74239_1830_1_176 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))) (ec74239_1830_1_206 P)

theorem ec74239_1830_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_117 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_113 ec74239_1830_1_117) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_113 ec74239_1830_1_117 Bool.false Bool.false (ec74239_1830_1_227 P)

theorem ec74239_1830_1_230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_1830_1_164 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1830_1_43 P) ec74239_1830_1_25) (Nat.add ec74239_1830_1_73 ec74239_1830_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_1830_1_164 P) (ec74239_1830_1_43 P) ec74239_1830_1_25 ec74239_1830_1_73 ec74239_1830_1_62 (ec74239_1830_1_165 P ec74239_1830_1_24 (ec74239_1830_1_43 P) (ec74239_1830_1_108 P) (ec74239_1830_1_186 P)) (ec74239_1830_1_166 P ec74239_1830_1_21 ec74239_1830_1_59 (nat_lit 1048576) (ec74239_1830_1_191 P))

theorem ec74239_1830_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_1830_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_1830_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_64 ec74239_1830_1_67) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_197 P (ec74239_1830_1_166 P ec74239_1830_1_46 ec74239_1830_1_61 (nat_lit 100) (ec74239_1830_1_165 P ec74239_1830_1_1 ec74239_1830_1_46 ec74239_1830_1_31 (ec74239_1830_1_188 P)))

theorem ec74239_1830_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_64 ec74239_1830_1_67) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_231 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec74239_1830_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 389932824)) ec74239_1830_1_109) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_109 Bool.true (nat_lit 389932824) (ec74239_1830_1_232 P)

theorem ec74239_1830_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_143 ec74239_1830_1_122) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_203 P (ec74239_1830_1_210 P)

theorem ec74239_1830_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_149 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_152 ec74239_1830_1_149) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_152 ec74239_1830_1_149 Bool.false Bool.false (ec74239_1830_1_234 P)

theorem ec74239_1830_1_236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1830_1_50 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1830_1_43 P) ec74239_1830_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_85 ec74239_1830_1_110) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_170 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1830_1_50 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1830_1_43 P) ec74239_1830_1_25) ec74239_1830_1_85 ec74239_1830_1_110 (ec74239_1830_1_171 P (ec74239_1830_1_50 P) ec74239_1830_1_82 (nat_lit 65536) (ec74239_1830_1_162 P ec74239_1830_1_35 (ec74239_1830_1_50 P) (ec74239_1830_1_140 P) (ec74239_1830_1_182 P))) (ec74239_1830_1_230 P)

theorem ec74239_1830_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_85 ec74239_1830_1_110) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_236 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_1830_1_43 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec74239_1830_1_2 P) ec74239_1830_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 140))).1)

theorem ec74239_1830_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_123 ec74239_1830_1_131) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_222 P (ec74239_1830_1_198 P)

theorem ec74239_1830_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.mul (Nat.succ (nat_lit 63)) ec74239_1830_1_136) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_167 P ec74239_1830_1_136 Bool.true (nat_lit 63) (ec74239_1830_1_237 P)

theorem ec74239_1830_1_240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_132 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_138 ec74239_1830_1_132) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_138 ec74239_1830_1_132 Bool.true Bool.false (ec74239_1830_1_239 P)

theorem ec74239_1830_1_241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_124 ec74239_1830_1_116) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_223 P (ec74239_1830_1_216 P)

theorem ec74239_1830_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_150 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_145 ec74239_1830_1_150) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_145 ec74239_1830_1_150 Bool.false Bool.true (ec74239_1830_1_241 P)

theorem ec74239_1830_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_70 ec74239_1830_1_111) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_202 P (ec74239_1830_1_233 P)

theorem ec74239_1830_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_113 ec74239_1830_1_117) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_229 P (ec74239_1830_1_224 P)

theorem ec74239_1830_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_142 ec74239_1830_1_147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_142 ec74239_1830_1_147 Bool.false Bool.false (ec74239_1830_1_244 P)

theorem ec74239_1830_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_138 ec74239_1830_1_132) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_240 P (ec74239_1830_1_199 P)

theorem ec74239_1830_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_152 ec74239_1830_1_149) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_235 P (ec74239_1830_1_228 P)

theorem ec74239_1830_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) ec74239_1830_1_159 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_173 ec74239_1830_1_159) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_169 P ec74239_1830_1_173 ec74239_1830_1_159 Bool.false Bool.true (ec74239_1830_1_247 P)

theorem ec74239_1830_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_142 ec74239_1830_1_147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_245 P (ec74239_1830_1_238 P)

theorem ec74239_1830_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_145 ec74239_1830_1_150) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_242 P (ec74239_1830_1_246 P)

theorem ec74239_1830_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_1830_1_164 P) (Nat.add ec74239_1830_1_173 ec74239_1830_1_159) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1830_1_248 P (ec74239_1830_1_250 P)

theorem ec74239_1830_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec74239_1830_1_42 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_1830_1_42 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 376352493316) ec74239_1830_1_55 (ec74239_1830_1_160 P) (Nat.add ec74239_1830_1_174 ec74239_1830_1_175) (ec74239_1830_1_169 P ec74239_1830_1_174 ec74239_1830_1_175 Bool.true Bool.true (ec74239_1830_1_169 P ec74239_1830_1_148 ec74239_1830_1_157 Bool.true Bool.false (ec74239_1830_1_169 P ec74239_1830_1_125 ec74239_1830_1_133 Bool.true Bool.true (ec74239_1830_1_167 P ec74239_1830_1_121 Bool.true (nat_lit 63) (ec74239_1830_1_207 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_1830_1_42 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec74239_1830_1_42 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_1830_1_89 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.K_le P))))) (ec74239_1830_1_243 P)) (ec74239_1830_1_249 P)) (ec74239_1830_1_251 P)) (@Eq.refl.{1} Bool Bool.true)

namespace Setup

variable {P} (C : Setup P)

@[reducible] noncomputable def ec74239_3176_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_281

@[reducible] noncomputable def ec74239_3176_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_298

@[reducible] noncomputable def ec74239_3176_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_318

@[reducible] noncomputable def ec74239_3176_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_334

@[reducible] noncomputable def ec74239_3176_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_344

@[reducible] noncomputable def ec74239_3176_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_356

@[reducible] noncomputable def ec74239_3176_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) ec74239_3176_1_378

@[reducible] noncomputable def ec74239_3176_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_448

@[reducible] noncomputable def ec74239_3176_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_455

@[reducible] noncomputable def ec74239_3176_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_473

@[reducible] noncomputable def ec74239_3176_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_479

@[reducible] noncomputable def ec74239_3176_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_504

@[reducible] noncomputable def ec74239_3176_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_511

@[reducible] noncomputable def ec74239_3176_1_530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_524

@[reducible] noncomputable def ec74239_3176_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_530

@[reducible] noncomputable def ec74239_3176_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_538

@[reducible] noncomputable def ec74239_3176_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_548

@[reducible] noncomputable def ec74239_3176_1_592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_582

@[reducible] noncomputable def ec74239_3176_1_601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_592

@[reducible] noncomputable def ec74239_3176_1_610 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_601

@[reducible] noncomputable def ec74239_3176_1_620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_610

@[reducible] noncomputable def ec74239_3176_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_620

@[reducible] noncomputable def ec74239_3176_1_637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_628

@[reducible] noncomputable def ec74239_3176_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_637

@[reducible] noncomputable def ec74239_3176_1_647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_643

@[reducible] noncomputable def ec74239_3176_1_862 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_288) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_288 ec74239_3176_1_36 (ec74239_3176_1_848 P)

@[reducible] noncomputable def ec74239_3176_1_884 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) ec74239_3176_1_314) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) ec74239_3176_1_314 ec74239_3176_1_43 (ec74239_3176_1_856 P)

@[reducible] noncomputable def ec74239_3176_1_899 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) ec74239_3176_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) ec74239_3176_1_303 (ec74239_3176_1_322 P) (ec74239_3176_1_862 P)

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


