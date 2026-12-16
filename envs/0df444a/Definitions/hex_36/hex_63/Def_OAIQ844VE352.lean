-- Prove2me | Definitions.hex_36.hex_63.Def_OAIQ844VE352
-- name    : OAIQ844VE352
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:57:18.083735+00:00
-- url     : https://prove2.me/theorems/36634ee0-3c7f-5ca5-a60a-cf40b508927b
-- title:
--   Definitions bundle OAIQ844VE352 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 121 declarations of OpenAI's Lean: 7 definitions and 114 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_96`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_417`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE334`, `OAIQ844VE335`, `OAIQ844VE338`, `OAIQ844VE339`, `OAIQ844VE340`, `OAIQ844VE341` and `OAIQ844VE342` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE360`, `OAIQ844VE363`, `OAIQ844VE364` and `OAIQ844VE365`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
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
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.LinearAlgebra.Dimension.Finrank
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_50.hex_88.Def_OAIQ844VE334
import Definitions.hex_09.hex_77.Def_OAIQ844VE335
import Definitions.hex_4f.hex_d0.Def_OAIQ844VE338
import Definitions.hex_27.hex_a9.Def_OAIQ844VE339
import Definitions.hex_58.hex_f3.Def_OAIQ844VE340
import Definitions.hex_b0.hex_20.Def_OAIQ844VE341
import Definitions.hex_a3.hex_8d.Def_OAIQ844VE342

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
@[reducible] noncomputable def ec73929_4268_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_89

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_102 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_96) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_96

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_96

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_113 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_106) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_106

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_106

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

include g

/-! ## Target -/

omit g in
theorem ec27162_8072_1_2799 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_2266 H K ec27162_8072_1_226 ec27162_8072_1_1179 ec27162_8072_1_1238 (ec27162_8072_1_2710 H K)

omit g in
theorem ec27162_8072_1_2843 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_2266 H K ec27162_8072_1_17 ec27162_8072_1_416 ec27162_8072_1_686 (ec27162_8072_1_2799 H K)

omit g in
theorem ec27162_8072_1_3470 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2272 H K

omit g in
theorem ec27162_8072_1_3479 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2062 H K

omit g in
theorem ec27162_8072_1_3489 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2348 H K

omit g in
theorem ec27162_8072_1_3500 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2352 H K

omit g in
theorem ec27162_8072_1_3509 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_336 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_1946 H K

omit g in
theorem ec27162_8072_1_3520 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_336 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_1941 H K

omit g in
theorem ec27162_8072_1_3527 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_1951 H K

omit g in
theorem ec27162_8072_1_3529 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2349 H K

omit g in
theorem ec27162_8072_1_3537 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_2894 H K

omit g in
theorem ec27162_8072_1_3539 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_1952 H K

omit g in
theorem ec27162_8072_1_3542 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2267 H K

omit g in
theorem ec27162_8072_1_3556 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_1470 H K

omit g in
theorem ec27162_8072_1_3558 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_2545 H K

omit g in
theorem ec27162_8072_1_3564 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2263 H K

omit g in
theorem ec27162_8072_1_3565 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_2543 H K

omit g in
theorem ec27162_8072_1_3568 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_1987 H B

omit g in
theorem ec27162_8072_1_3573 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_2801 H K

omit g in
theorem ec27162_8072_1_3585 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2053 H K

omit g in
theorem ec27162_8072_1_3592 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2872 H B

omit g in
theorem ec27162_8072_1_3593 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_2799 H K

omit g in
theorem ec27162_8072_1_3594 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_219 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_1476 H K

omit g in
theorem ec27162_8072_1_3600 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_185 (ec27162_8072_1_1899 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2836 H K

omit g in
theorem ec27162_8072_1_3605 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_2269 H K

omit g in
theorem ec27162_8072_1_3609 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2239 H B

omit g in
theorem ec27162_8072_1_3630 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_2843 H K

omit g in
theorem ec27162_8072_1_3676 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2949 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3775 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_3593 H K

omit g in
theorem ec27162_8072_1_3782 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_162 (ec27162_8072_1_1354 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3495 H K

omit g in
theorem ec27162_8072_1_3821 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_6 ec27162_8072_1_733 :=
  fun (H K : Real) ↦ ec27162_8072_1_3561 H K

omit g in
theorem ec27162_8072_1_3849 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_3573 H K

omit g in
theorem ec27162_8072_1_3852 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_3493 H K

omit g in
theorem ec27162_8072_1_3860 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_185 (ec27162_8072_1_1899 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3600 H K

omit g in
theorem ec27162_8072_1_3868 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_3630 H K

omit g in
theorem ec27162_8072_1_3945 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3676 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3978 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_185 (ec27162_8072_1_1899 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3860 H K

omit g in
theorem ec27162_8072_1_3982 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_3775 H K

omit g in
theorem ec27162_8072_1_3990 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_201 (ec27162_8072_1_1350 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3790 H K

omit g in
theorem ec27162_8072_1_4019 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) ec27162_8072_1_6 ec27162_8072_1_733 :=
  fun (H K : Real) ↦ ec27162_8072_1_3821 H K

omit g in
theorem ec27162_8072_1_4034 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_3852 H K

omit g in
theorem ec27162_8072_1_4076 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_3868 H K

omit g in
theorem ec27162_8072_1_4085 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_3849 H K

omit g in
theorem ec27162_8072_1_4112 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) ec27162_8072_1_162 (ec27162_8072_1_1354 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3782 H K

omit g in
theorem ec27162_8072_1_4243 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3945 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4384 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_4034 H K

omit g in
theorem ec27162_8072_1_4400 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_3982 H K

omit g in
theorem ec27162_8072_1_4466 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_185 (ec27162_8072_1_1899 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3978 H K

omit g in
theorem ec27162_8072_1_4479 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_4076 H K

omit g in
theorem ec27162_8072_1_4482 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_4085 H K

omit g in
theorem ec27162_8072_1_4494 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_201 (ec27162_8072_1_1350 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3990 H K

omit g in
theorem ec27162_8072_1_4551 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_4050 H K

omit g in
theorem ec27162_8072_1_4761 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_4551 H K

omit g in
theorem ec27162_8072_1_4778 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_4479 H K

omit g in
theorem ec27162_8072_1_4857 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_4400 H K

omit g in
theorem ec27162_8072_1_4992 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_4761 H K

omit g in
theorem ec27162_8072_1_5027 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4760 H K

omit g in
theorem ec27162_8072_1_5157 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_4857 H K

omit g in
theorem ec27162_8072_1_5158 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_4778 H K

omit g in
theorem ec27162_8072_1_5324 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5027 H K

omit g in
theorem ec27162_8072_1_5337 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_5158 H K

omit g in
theorem ec27162_8072_1_5342 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_5157 H K

omit g in
theorem ec27162_8072_1_5359 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_5172 H B

omit g in
theorem ec27162_8072_1_5382 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_4992 H K

omit g in
theorem ec27162_8072_1_5711 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_5337 H K

omit g in
theorem ec27162_8072_1_5713 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_5382 H K

omit g in
theorem ec27162_8072_1_5726 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_5342 H K

omit g in
theorem ec27162_8072_1_5755 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5324 H K

omit g in
theorem ec27162_8072_1_5756 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_5359 H B

omit g in
theorem ec27162_8072_1_6004 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5755 H K

omit g in
theorem ec27162_8072_1_6005 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_5756 H B

omit g in
theorem ec27162_8072_1_6022 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_5713 H K

omit g in
theorem ec27162_8072_1_6058 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_5726 H K

omit g in
theorem ec27162_8072_1_6112 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_5711 H K

omit g in
theorem ec27162_8072_1_6230 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6005 H B

omit g in
theorem ec27162_8072_1_6240 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_6112 H K

omit g in
theorem ec27162_8072_1_6264 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_6058 H K

omit g in
theorem ec27162_8072_1_6284 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6004 H K

omit g in
theorem ec27162_8072_1_6294 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_6022 H K

omit g in
theorem ec27162_8072_1_6392 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_6240 H K

omit g in
theorem ec27162_8072_1_6399 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6284 H K

omit g in
theorem ec27162_8072_1_6404 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_6294 H K

omit g in
theorem ec27162_8072_1_6419 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6230 H B

omit g in
theorem ec27162_8072_1_6441 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_6264 H K

omit g in
theorem ec27162_8072_1_6588 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6419 H B

omit g in
theorem ec27162_8072_1_6680 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_6441 H K

omit g in
theorem ec27162_8072_1_6701 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_6392 H K

omit g in
theorem ec27162_8072_1_6709 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6399 H K

omit g in
theorem ec27162_8072_1_6713 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_6404 H K

omit g in
theorem ec27162_8072_1_6772 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_6713 H K

omit g in
theorem ec27162_8072_1_6780 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_6701 H K

omit g in
theorem ec27162_8072_1_6784 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6709 H K

omit g in
theorem ec27162_8072_1_6849 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6588 H B

omit g in
theorem ec27162_8072_1_6900 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_6680 H K

omit g in
theorem ec27162_8072_1_6975 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_6772 H K

omit g in
theorem ec27162_8072_1_7020 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_6849 H B

omit g in
theorem ec27162_8072_1_7073 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_6900 H K

omit g in
theorem ec27162_8072_1_7108 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6784 H K

omit g in
theorem ec27162_8072_1_7109 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_6780 H K

omit g in
theorem ec27162_8072_1_7164 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_7073 H K

omit g in
theorem ec27162_8072_1_7168 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7108 H K

omit g in
theorem ec27162_8072_1_7188 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_7020 H B

omit g in
theorem ec27162_8072_1_7193 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_6975 H K

omit g in
theorem ec27162_8072_1_7267 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_7109 H K

omit g in
theorem ec27162_8072_1_7354 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_7164 H K

omit g in
theorem ec27162_8072_1_7365 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7168 H K

omit g in
theorem ec27162_8072_1_7373 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_7193 H K

omit g in
theorem ec27162_8072_1_7408 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_7267 H K

omit g in
theorem ec27162_8072_1_7482 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_7188 H B

omit g in
theorem ec27162_8072_1_7569 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_331 ec27162_8072_1_1806 :=
  fun (H K : Real) ↦ ec27162_8072_1_7373 H K

omit g in
theorem ec27162_8072_1_7587 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_226 ec27162_8072_1_1238 :=
  fun (H K : Real) ↦ ec27162_8072_1_7354 H K

omit g in
theorem ec27162_8072_1_7628 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_7482 H B

omit g in
theorem ec27162_8072_1_7629 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) ec27162_8072_1_17 ec27162_8072_1_686 :=
  fun (H K : Real) ↦ ec27162_8072_1_7408 H K

omit g in
theorem ec27162_8072_1_7650 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7365 H K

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

@[reducible] noncomputable def ec74239_1547_1_292 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_250 P) ec74239_1547_1_88

@[reducible] noncomputable def ec74239_1547_1_417 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_254

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


