-- Prove2me | Definitions.hex_b4.hex_aa.Def_OAIQ844VE554
-- name    : OAIQ844VE554
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:38:50.068675+00:00
-- url     : https://prove2.me/theorems/b4aa7279-6dc3-51bf-bab9-043f53c471fd
-- title:
--   Definitions bundle OAIQ844VE554 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 474 declarations of OpenAI's Lean: 237 definitions and 237 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_232`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_273`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_295`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_301`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_309`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_318`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_328`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_331`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_336`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_340`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_398`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_400`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_475`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_95`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_141` and 197 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528` and `OAIQ844VE538` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE562` and `OAIQ844VE582`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e7.hex_9a.Def_OAIQ844VE528
import Definitions.hex_aa.hex_0c.Def_OAIQ844VE538

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

@[reducible] noncomputable def ec82752_2503_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_69

@[reducible] noncomputable def ec82752_2503_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_69

@[reducible] noncomputable def ec82752_2503_1_111 :
    Nat :=
  ec82752_2503_1_105 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_115 :
    Nat :=
  ec82752_2503_1_95 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_123

@[reducible] noncomputable def ec82752_2503_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_123

@[reducible] noncomputable def ec82752_2503_1_141 :
    Nat :=
  ec82752_2503_1_137 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_148 :
    Nat :=
  ec82752_2503_1_95 ec82752_2503_1_20

@[reducible] noncomputable def ec82752_2503_1_156 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_2503_1_115

@[reducible] noncomputable def ec82752_2503_1_162 :
    Nat :=
  ec82752_2503_1_105 ec82752_2503_1_20

@[reducible] noncomputable def ec82752_2503_1_165 :
    Nat :=
  ec82752_2503_1_136 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_186 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_2503_1_162

@[reducible] noncomputable def ec82752_2503_1_190 :
    Nat :=
  ec82752_2503_1_95 ec82752_2503_1_46

@[reducible] noncomputable def ec82752_2503_1_191 :
    Nat :=
  ec82752_2503_1_136 ec82752_2503_1_16

@[reducible] noncomputable def ec82752_2503_1_193 :
    Nat :=
  ec82752_2503_1_105 ec82752_2503_1_46

@[reducible] noncomputable def ec82752_2503_1_195 :
    Nat :=
  Nat.mul (nat_lit 61479) ec82752_2503_1_165

@[reducible] noncomputable def ec82752_2503_1_199 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_2503_1_165

@[reducible] noncomputable def ec82752_2503_1_202 :
    Nat :=
  Nat.mul (nat_lit 594) ec82752_2503_1_148

@[reducible] noncomputable def ec82752_2503_1_205 :
    Nat :=
  ec82752_2503_1_137 ec82752_2503_1_16

@[reducible] noncomputable def ec82752_2503_1_217 :
    Nat :=
  ec82752_2503_1_136 ec82752_2503_1_36

@[reducible] noncomputable def ec82752_2503_1_223 :
    Nat :=
  ec82752_2503_1_137 ec82752_2503_1_36

@[reducible] noncomputable def ec82752_2503_1_224 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_2503_1_193

@[reducible] noncomputable def ec82752_2503_1_227 :
    Nat :=
  Nat.mul (nat_lit 6) ec82752_2503_1_217

@[reducible] noncomputable def ec82752_2503_1_228 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_2503_1_223

@[reducible] noncomputable def ec82752_2503_1_229 :
    Nat :=
  ec82752_2503_1_137 ec82752_2503_1_77

@[reducible] noncomputable def ec82752_2503_1_232 :
    Nat :=
  ec82752_2503_1_136 ec82752_2503_1_77

@[reducible] noncomputable def ec82752_2503_1_241 :
    Nat :=
  Nat.mul (nat_lit 6400) ec82752_2503_1_229

@[reducible] noncomputable def ec82752_2503_1_273 :
    Nat :=
  Nat.add ec82752_2503_1_156 ec82752_2503_1_186

@[reducible] noncomputable def ec82752_2503_1_295 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec82752_2503_1_273

@[reducible] noncomputable def ec82752_2503_1_301 :
    Nat :=
  Nat.add ec82752_2503_1_202 ec82752_2503_1_224

@[reducible] noncomputable def ec82752_2503_1_309 :
    Nat :=
  Nat.add ec82752_2503_1_199 ec82752_2503_1_228

@[reducible] noncomputable def ec82752_2503_1_318 :
    Nat :=
  ec82752_2503_1_9 ec82752_2503_1_301

@[reducible] noncomputable def ec82752_2503_1_328 :
    Nat :=
  Nat.add ec82752_2503_1_195 ec82752_2503_1_241

@[reducible] noncomputable def ec82752_2503_1_331 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec82752_2503_1_309

@[reducible] noncomputable def ec82752_2503_1_336 :
    Nat :=
  Nat.add ec82752_2503_1_227 ec82752_2503_1_232

@[reducible] noncomputable def ec82752_2503_1_340 :
    Nat :=
  ec82752_2503_1_9 ec82752_2503_1_328

@[reducible] noncomputable def ec82752_2503_1_398 :
    Nat :=
  Nat.add ec82752_2503_1_336 ec82752_2503_1_205

@[reducible] noncomputable def ec82752_2503_1_400 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec82752_2503_1_398

theorem ec82752_2503_1_407 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 ec82752_2503_1_123 ec82752_2503_1_384 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384

theorem ec82752_2503_1_408 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384

theorem ec82752_2503_1_409 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384

theorem ec82752_2503_1_410 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384

theorem ec82752_2503_1_412 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_411 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_411 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_2503_1_411

theorem ec82752_2503_1_413 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_411 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_411 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_411 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_2503_1_411

theorem ec82752_2503_1_414 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_2503_1_411

theorem ec82752_2503_1_415 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_2503_1_411

theorem ec82752_2503_1_416 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_411 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_2503_1_411

theorem ec82752_2503_1_419 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395

theorem ec82752_2503_1_422 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 ec82752_2503_1_69 ec82752_2503_1_395 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395

theorem ec82752_2503_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393

theorem ec82752_2503_1_424 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393

theorem ec82752_2503_1_425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393

theorem ec82752_2503_1_429 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395

theorem ec82752_2503_1_430 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395

theorem ec82752_2503_1_431 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_426 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_426 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_2503_1_426

theorem ec82752_2503_1_432 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_427 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_2503_1_427

theorem ec82752_2503_1_433 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_2503_1_426

theorem ec82752_2503_1_434 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_426 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_2503_1_426

theorem ec82752_2503_1_435 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_2503_1_427

theorem ec82752_2503_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P)

theorem ec82752_2503_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_78 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P)

theorem ec82752_2503_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_438 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_438 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_2503_1_438 P)

theorem ec82752_2503_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_438 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_438 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_2503_1_438 P)

theorem ec82752_2503_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_438 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_438 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_2503_1_438 P)

theorem ec82752_2503_1_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_82 d) :=
  ec82752_2503_1_122 ec82752_2503_1_406

theorem ec82752_2503_1_450 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_82 d) :=
  ec82752_2503_1_131 ec82752_2503_1_406

theorem ec82752_2503_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406 d t :=
  ec82752_2503_1_120 ec82752_2503_1_406

theorem ec82752_2503_1_456 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_2503_1_451

theorem ec82752_2503_1_457 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_451 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_2503_1_451

theorem ec82752_2503_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_82 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_122 (ec82752_2503_1_420 P)

theorem ec82752_2503_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_82 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_131 (ec82752_2503_1_420 P)

theorem ec82752_2503_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P) ec82752_2503_1_82 (ec82752_2503_1_420 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_130 (ec82752_2503_1_420 P)

theorem ec82752_2503_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_120 (ec82752_2503_1_420 P)

theorem ec82752_2503_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_460 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_460 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_2503_1_460 P)

theorem ec82752_2503_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_460 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_460 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_2503_1_460 P)

theorem ec82752_2503_1_468 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_2503_1_62) ec82752_2503_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec82752_2503_1_62)) (Nat.mul n ec82752_2503_1_165) :=
  ec82752_2503_1_415 ec82752_2503_1_62 ec82752_2503_1_165

@[reducible] noncomputable def ec82752_2503_1_475 :
    Nat :=
  Nat.add ec82752_2503_1_340 ec82752_2503_1_400

theorem ec82752_2503_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P) ec82752_2503_1_43 (ec82752_2503_1_254 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_378 P ec82752_2503_1_43 (ec82752_2503_1_72 P) (ec82752_2503_1_254 P) (ec82752_2503_1_375 P)

theorem ec82752_2503_1_498 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 ec82752_2503_1_77 ec82752_2503_1_308 :=
  ec82752_2503_1_408 ec82752_2503_1_77 ec82752_2503_1_28 ec82752_2503_1_308 ec82752_2503_1_407

theorem ec82752_2503_1_499 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 ec82752_2503_1_38 ec82752_2503_1_347 :=
  ec82752_2503_1_424 ec82752_2503_1_38 ec82752_2503_1_33 ec82752_2503_1_347 ec82752_2503_1_418

theorem ec82752_2503_1_500 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 ec82752_2503_1_46 ec82752_2503_1_348 :=
  ec82752_2503_1_429 ec82752_2503_1_46 ec82752_2503_1_29 ec82752_2503_1_348 ec82752_2503_1_422

theorem ec82752_2503_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P) ec82752_2503_1_0 (ec82752_2503_1_140 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_378 P ec82752_2503_1_0 ec82752_2503_1_62 (ec82752_2503_1_140 P) (ec82752_2503_1_492 P)

theorem ec82752_2503_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P) ec82752_2503_1_43 ec82752_2503_1_370 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_464 P ec82752_2503_1_43 (ec82752_2503_1_72 P) ec82752_2503_1_370 (ec82752_2503_1_463 P)

theorem ec82752_2503_1_510 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 ec82752_2503_1_36 ec82752_2503_1_246 :=
  ec82752_2503_1_408 ec82752_2503_1_36 ec82752_2503_1_33 ec82752_2503_1_246 ec82752_2503_1_498

theorem ec82752_2503_1_512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 ec82752_2503_1_20 ec82752_2503_1_167 :=
  ec82752_2503_1_429 ec82752_2503_1_20 ec82752_2503_1_252 ec82752_2503_1_167 ec82752_2503_1_500

theorem ec82752_2503_1_513 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 ec82752_2503_1_14 ec82752_2503_1_144 :=
  ec82752_2503_1_424 ec82752_2503_1_14 ec82752_2503_1_252 ec82752_2503_1_144 ec82752_2503_1_499

theorem ec82752_2503_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_420 P) ec82752_2503_1_0 ec82752_2503_1_143 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_464 P ec82752_2503_1_0 ec82752_2503_1_288 ec82752_2503_1_143 (ec82752_2503_1_507 P)

theorem ec82752_2503_1_520 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 ec82752_2503_1_16 ec82752_2503_1_163 :=
  ec82752_2503_1_408 ec82752_2503_1_16 ec82752_2503_1_31 ec82752_2503_1_163 ec82752_2503_1_510

theorem ec82752_2503_1_523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_2503_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_123 (nat_lit 1)) :=
  ec82752_2503_1_409 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec82752_2503_1_520

theorem ec82752_2503_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_411 (Nat.add ec82752_2503_1_331 ec82752_2503_1_475) (Bool.or Bool.true Bool.true) :=
  ec82752_2503_1_413 ec82752_2503_1_331 ec82752_2503_1_475 Bool.true Bool.true (ec82752_2503_1_412 ec82752_2503_1_309 Bool.true (nat_lit 38399) (ec82752_2503_1_416 ec82752_2503_1_107 ec82752_2503_1_66 ec82752_2503_1_199 ec82752_2503_1_228 (ec82752_2503_1_468 (nat_lit 69) ec82752_2503_1_523) (ec82752_2503_1_414 ec82752_2503_1_33 ec82752_2503_1_223 (nat_lit 100) (ec82752_2503_1_410 ec82752_2503_1_36 ec82752_2503_1_33 ec82752_2503_1_246 ec82752_2503_1_498)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 (Nat.add ec82752_2503_1_276 ec82752_2503_1_296) ec82752_2503_1_107 ec82752_2503_1_66 (Nat.mul (nat_lit 69) ec82752_2503_1_125) (Nat.mul (nat_lit 100) ec82752_2503_1_183) (ec82752_2503_1_432 ec82752_2503_1_62 ec82752_2503_1_125 (nat_lit 69) (ec82752_2503_1_423 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec82752_2503_1_513)) (ec82752_2503_1_435 ec82752_2503_1_33 ec82752_2503_1_183 (nat_lit 100) (ec82752_2503_1_425 ec82752_2503_1_38 ec82752_2503_1_33 ec82752_2503_1_347 ec82752_2503_1_418)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_2503_1_427 ec82752_2503_1_276 ec82752_2503_1_296 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_2503_1_427 ec82752_2503_1_107 ec82752_2503_1_263 ec82752_2503_1_152 ec82752_2503_1_181 (ec82752_2503_1_435 ec82752_2503_1_62 ec82752_2503_1_121 (nat_lit 69) (ec82752_2503_1_425 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec82752_2503_1_513)) (ec82752_2503_1_432 ec82752_2503_1_252 ec82752_2503_1_169 (nat_lit 100) (ec82752_2503_1_423 ec82752_2503_1_14 ec82752_2503_1_252 ec82752_2503_1_144 ec82752_2503_1_499)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_2503_1_427 ec82752_2503_1_271 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_2503_1_427 ec82752_2503_1_252 ec82752_2503_1_33 ec82752_2503_1_145 ec82752_2503_1_198 (ec82752_2503_1_425 ec82752_2503_1_14 ec82752_2503_1_252 ec82752_2503_1_144 ec82752_2503_1_499) (ec82752_2503_1_423 ec82752_2503_1_38 ec82752_2503_1_33 ec82752_2503_1_347 ec82752_2503_1_418) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec82752_2503_1_413 ec82752_2503_1_340 ec82752_2503_1_400 Bool.true Bool.false (ec82752_2503_1_412 ec82752_2503_1_328 Bool.true (nat_lit 99) (ec82752_2503_1_416 ec82752_2503_1_90 ec82752_2503_1_65 ec82752_2503_1_195 ec82752_2503_1_241 (ec82752_2503_1_468 (nat_lit 61479) ec82752_2503_1_523) (ec82752_2503_1_414 ec82752_2503_1_28 ec82752_2503_1_229 (nat_lit 6400) (ec82752_2503_1_410 ec82752_2503_1_77 ec82752_2503_1_28 ec82752_2503_1_308 ec82752_2503_1_407)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 (Nat.add ec82752_2503_1_305 ec82752_2503_1_304) ec82752_2503_1_90 ec82752_2503_1_65 (Nat.mul (nat_lit 61479) ec82752_2503_1_134) (Nat.mul (nat_lit 6400) ec82752_2503_1_147) (ec82752_2503_1_359 ec82752_2503_1_62 ec82752_2503_1_134 (nat_lit 61479) (ec82752_2503_1_356 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec82752_2503_1_502)) (ec82752_2503_1_365 ec82752_2503_1_28 ec82752_2503_1_147 (nat_lit 6400) (ec82752_2503_1_352 ec82752_2503_1_1 ec82752_2503_1_28 ec82752_2503_1_158 ec82752_2503_1_488)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_2503_1_355 ec82752_2503_1_305 ec82752_2503_1_304 Bool.true Bool.false (ec82752_2503_1_361 ec82752_2503_1_285 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_2503_1_355 ec82752_2503_1_93 ec82752_2503_1_67 ec82752_2503_1_161 ec82752_2503_1_218 (ec82752_2503_1_365 ec82752_2503_1_62 ec82752_2503_1_119 (nat_lit 20493) (ec82752_2503_1_352 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec82752_2503_1_502)) (ec82752_2503_1_359 ec82752_2503_1_29 ec82752_2503_1_203 (nat_lit 12800) (ec82752_2503_1_356 ec82752_2503_1_44 ec82752_2503_1_29 ec82752_2503_1_248 ec82752_2503_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec82752_2503_1_69 ec82752_2503_1_395 (Nat.add ec82752_2503_1_295 ec82752_2503_1_318) ec82752_2503_1_93 ec82752_2503_1_67 (Nat.mul (nat_lit 20493) ec82752_2503_1_111) (Nat.mul (nat_lit 12800) ec82752_2503_1_190) (ec82752_2503_1_434 ec82752_2503_1_62 ec82752_2503_1_111 (nat_lit 20493) (ec82752_2503_1_419 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec82752_2503_1_512)) (ec82752_2503_1_433 ec82752_2503_1_29 ec82752_2503_1_190 (nat_lit 12800) (ec82752_2503_1_430 ec82752_2503_1_46 ec82752_2503_1_29 ec82752_2503_1_348 ec82752_2503_1_422)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_2503_1_426 ec82752_2503_1_295 ec82752_2503_1_318 Bool.true Bool.false (ec82752_2503_1_431 ec82752_2503_1_273 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_2503_1_426 ec82752_2503_1_107 ec82752_2503_1_263 ec82752_2503_1_156 ec82752_2503_1_186 (ec82752_2503_1_433 ec82752_2503_1_62 ec82752_2503_1_115 (nat_lit 69) (ec82752_2503_1_430 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec82752_2503_1_512)) (ec82752_2503_1_434 ec82752_2503_1_252 ec82752_2503_1_162 (nat_lit 100) (ec82752_2503_1_419 ec82752_2503_1_20 ec82752_2503_1_252 ec82752_2503_1_167 ec82752_2503_1_500)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec82752_2503_1_431 ec82752_2503_1_301 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec82752_2503_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec82752_2503_1_252) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec82752_2503_1_29) ec82752_2503_1_202 ec82752_2503_1_224 (ec82752_2503_1_433 ec82752_2503_1_252 ec82752_2503_1_148 (nat_lit 594) (ec82752_2503_1_430 ec82752_2503_1_20 ec82752_2503_1_252 ec82752_2503_1_167 ec82752_2503_1_500)) (ec82752_2503_1_434 ec82752_2503_1_29 ec82752_2503_1_193 (nat_lit 256) (ec82752_2503_1_419 ec82752_2503_1_46 ec82752_2503_1_29 ec82752_2503_1_348 ec82752_2503_1_422)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec82752_2503_1_361 ec82752_2503_1_283 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_2503_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec82752_2503_1_29) ec82752_2503_1_28 ec82752_2503_1_220 ec82752_2503_1_146 (ec82752_2503_1_365 ec82752_2503_1_29 ec82752_2503_1_206 (nat_lit 6) (ec82752_2503_1_352 ec82752_2503_1_44 ec82752_2503_1_29 ec82752_2503_1_248 ec82752_2503_1_354)) (ec82752_2503_1_356 ec82752_2503_1_1 ec82752_2503_1_28 ec82752_2503_1_158 ec82752_2503_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec82752_2503_1_412 ec82752_2503_1_398 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_2503_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec82752_2503_1_60 ec82752_2503_1_28) ec82752_2503_1_31 ec82752_2503_1_336 ec82752_2503_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec82752_2503_1_411 ec82752_2503_1_60 ec82752_2503_1_28 ec82752_2503_1_227 ec82752_2503_1_232 (ec82752_2503_1_415 ec82752_2503_1_33 ec82752_2503_1_217 (nat_lit 6) (ec82752_2503_1_409 ec82752_2503_1_36 ec82752_2503_1_33 ec82752_2503_1_246 ec82752_2503_1_498)) (ec82752_2503_1_409 ec82752_2503_1_77 ec82752_2503_1_28 ec82752_2503_1_308 ec82752_2503_1_407)) (ec82752_2503_1_410 ec82752_2503_1_16 ec82752_2503_1_31 ec82752_2503_1_163 ec82752_2503_1_510) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec82752_2503_1_559 :
    @LT.lt.{0} Real Real.instLT ec82752_2503_1_101 ec82752_2503_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec82752_2503_1_123 ec82752_2503_1_384 (Nat.add ec82752_2503_1_331 ec82752_2503_1_475) ec82752_2503_1_101 ec82752_2503_1_68 (Nat.mul (nat_lit 3519) ec82752_2503_1_141) (Nat.mul (nat_lit 256) ec82752_2503_1_191) (ec82752_2503_1_414 ec82752_2503_1_62 ec82752_2503_1_141 (nat_lit 3519) (ec82752_2503_1_410 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec82752_2503_1_520)) (ec82752_2503_1_415 ec82752_2503_1_31 ec82752_2503_1_191 (nat_lit 256) (ec82752_2503_1_409 ec82752_2503_1_16 ec82752_2503_1_31 ec82752_2503_1_163 ec82752_2503_1_510)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec82752_2503_1_552

theorem ec82752_2503_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)

theorem ec82752_2503_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_159 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)

theorem ec82752_2503_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)

theorem ec82752_2503_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_159 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)

theorem ec82752_2503_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_617 P t i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_617 P t i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_617 P t i) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_2503_1_617 P t i)

theorem ec82752_2503_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_128 (ec82752_2503_1_613 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_619 P t i ec82752_2503_1_128 (ec82752_2503_1_358 P) (ec82752_2503_1_613 P t i) (ec82752_2503_1_616 P t i)

theorem ec82752_2503_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_74 (ec82752_2503_1_612 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_619 P t i ec82752_2503_1_74 (ec82752_2503_1_377 P) (ec82752_2503_1_612 P t i) (ec82752_2503_1_622 P t i)

theorem ec82752_2503_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_54 (ec82752_2503_1_611 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_619 P t i ec82752_2503_1_54 (ec82752_2503_1_364 P) (ec82752_2503_1_611 P t i) (ec82752_2503_1_623 P t i)

theorem ec82752_2503_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_19 (ec82752_2503_1_608 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_619 P t i ec82752_2503_1_19 (ec82752_2503_1_379 P) (ec82752_2503_1_608 P t i) (ec82752_2503_1_624 P t i)

theorem ec82752_2503_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_616 P t i

theorem ec82752_2503_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_54 (ec82752_2503_1_611 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_624 P t i

theorem ec82752_2503_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_159 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_620 P t i

theorem ec82752_2503_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_617 P t i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_617 P t i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_617 P t i) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_621 P t i

theorem ec82752_2503_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_19 (ec82752_2503_1_608 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_625 P t i

theorem ec82752_2503_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_128 (ec82752_2503_1_613 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_622 P t i

theorem ec82752_2503_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_159 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_618 P t i

theorem ec82752_2503_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) ec82752_2503_1_74 (ec82752_2503_1_612 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) ↦ ec82752_2503_1_623 P t i

theorem ec82752_2503_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)), Not (@LE.le.{0} Real Real.instLE (ec82752_2503_1_603 P t i) (ec82752_2503_1_368 P)) → @LT.lt.{0} Real Real.instLT (ec82752_2503_1_368 P) (ec82752_2503_1_638 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (h : Not (@LE.le.{0} Real Real.instLE (ec82752_2503_1_603 P t i) (ec82752_2503_1_368 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec82752_2503_1_638 P t i) (ec82752_2503_1_368 P) h

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec91734_1105_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_33

@[reducible] noncomputable def ec91734_1105_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_42

@[reducible] noncomputable def ec91734_1105_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_42

@[reducible] noncomputable def ec91734_1105_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_33

@[reducible] noncomputable def ec91734_1105_1_75 :
    Nat :=
  ec91734_1105_1_57 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_76 :
    Nat :=
  ec91734_1105_1_59 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_79 :
    Nat :=
  ec91734_1105_1_61 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_82 :
    Nat :=
  ec91734_1105_1_65 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_87

@[reducible] noncomputable def ec91734_1105_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_80

@[reducible] noncomputable def ec91734_1105_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_74

@[reducible] noncomputable def ec91734_1105_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_69

@[reducible] noncomputable def ec91734_1105_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_69

@[reducible] noncomputable def ec91734_1105_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_68

@[reducible] noncomputable def ec91734_1105_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_83

@[reducible] noncomputable def ec91734_1105_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_68

@[reducible] noncomputable def ec91734_1105_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_67

@[reducible] noncomputable def ec91734_1105_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_87

@[reducible] noncomputable def ec91734_1105_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_67

@[reducible] noncomputable def ec91734_1105_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_70

@[reducible] noncomputable def ec91734_1105_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_70

@[reducible] noncomputable def ec91734_1105_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_83

@[reducible] noncomputable def ec91734_1105_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_74

@[reducible] noncomputable def ec91734_1105_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_80

@[reducible] noncomputable def ec91734_1105_1_114 :
    Nat :=
  ec91734_1105_1_91 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_117 :
    Nat :=
  ec91734_1105_1_61 ec91734_1105_1_6

theorem ec91734_1105_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) ec91734_1105_1_68) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6380) ec91734_1105_1_68 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6380) ec91734_1105_1_68

@[reducible] noncomputable def ec91734_1105_1_120 :
    Nat :=
  ec91734_1105_1_112 (nat_lit 1)

theorem ec91734_1105_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) ec91734_1105_1_68), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 s ec91734_1105_1_68 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6380) ec91734_1105_1_68

theorem ec91734_1105_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) ec91734_1105_1_68) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6380) ec91734_1105_1_68 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6380) ec91734_1105_1_68

@[reducible] noncomputable def ec91734_1105_1_123 :
    Nat :=
  ec91734_1105_1_92 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_125 :
    Nat :=
  ec91734_1105_1_111 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_126 :
    Nat :=
  ec91734_1105_1_104 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_127 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_1105_1_82

@[reducible] noncomputable def ec91734_1105_1_128 :
    Nat :=
  ec91734_1105_1_96 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_129 :
    Nat :=
  ec91734_1105_1_97 (nat_lit 1)

theorem ec91734_1105_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec91734_1105_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5612) ec91734_1105_1_80

theorem ec91734_1105_1_131 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec91734_1105_1_80), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 s ec91734_1105_1_80 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5612) ec91734_1105_1_80

theorem ec91734_1105_1_132 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec91734_1105_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5612) ec91734_1105_1_80

theorem ec91734_1105_1_133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec91734_1105_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5612) ec91734_1105_1_80

@[reducible] noncomputable def ec91734_1105_1_135 :
    Nat :=
  ec91734_1105_1_59 ec91734_1105_1_6

@[reducible] noncomputable def ec91734_1105_1_136 :
    Nat :=
  ec91734_1105_1_107 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_137 :
    Nat :=
  ec91734_1105_1_106 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_138 :
    Nat :=
  ec91734_1105_1_98 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_139 :
    Nat :=
  Nat.mul (nat_lit 8000000) ec91734_1105_1_76

theorem ec91734_1105_1_140 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec91734_1105_1_80) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5612) ec91734_1105_1_80 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5612) ec91734_1105_1_80

@[reducible] noncomputable def ec91734_1105_1_142 :
    Nat :=
  ec91734_1105_1_102 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_143 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1105_1_79

@[reducible] noncomputable def ec91734_1105_1_144 :
    Nat :=
  ec91734_1105_1_110 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_145 :
    Nat :=
  ec91734_1105_1_105 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_146 :
    Nat :=
  ec91734_1105_1_103 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_147 :
    Nat :=
  ec91734_1105_1_89 (nat_lit 1)

theorem ec91734_1105_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) ec91734_1105_1_68) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6380) ec91734_1105_1_68

@[reducible] noncomputable def ec91734_1105_1_150 :
    Nat :=
  ec91734_1105_1_57 ec91734_1105_1_2

@[reducible] noncomputable def ec91734_1105_1_151 :
    Nat :=
  ec91734_1105_1_108 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_152 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1105_1_75

@[reducible] noncomputable def ec91734_1105_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_134

@[reducible] noncomputable def ec91734_1105_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_149

@[reducible] noncomputable def ec91734_1105_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_134

@[reducible] noncomputable def ec91734_1105_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_149

@[reducible] noncomputable def ec91734_1105_1_157 :
    Nat :=
  Nat.mul (nat_lit 1467) ec91734_1105_1_138

@[reducible] noncomputable def ec91734_1105_1_159 :
    Nat :=
  Nat.mul (nat_lit 1467) ec91734_1105_1_146

@[reducible] noncomputable def ec91734_1105_1_162 :
    Nat :=
  ec91734_1105_1_104 ec91734_1105_1_10

@[reducible] noncomputable def ec91734_1105_1_163 :
    Nat :=
  ec91734_1105_1_91 ec91734_1105_1_14

@[reducible] noncomputable def ec91734_1105_1_164 :
    Nat :=
  Nat.add ec91734_1105_1_135 (nat_lit 0)

@[reducible] noncomputable def ec91734_1105_1_165 :
    Nat :=
  ec91734_1105_1_156 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_167 :
    Nat :=
  ec91734_1105_1_111 ec91734_1105_1_4

@[reducible] noncomputable def ec91734_1105_1_169 :
    Nat :=
  ec91734_1105_1_110 ec91734_1105_1_5

@[reducible] noncomputable def ec91734_1105_1_171 :
    Nat :=
  ec91734_1105_1_154 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_173 :
    Nat :=
  ec91734_1105_1_96 ec91734_1105_1_18

@[reducible] noncomputable def ec91734_1105_1_175 :
    Nat :=
  ec91734_1105_1_98 ec91734_1105_1_21

@[reducible] noncomputable def ec91734_1105_1_176 :
    Nat :=
  ec91734_1105_1_103 ec91734_1105_1_21

@[reducible] noncomputable def ec91734_1105_1_177 :
    Nat :=
  ec91734_1105_1_97 ec91734_1105_1_18

@[reducible] noncomputable def ec91734_1105_1_179 :
    Nat :=
  ec91734_1105_1_102 ec91734_1105_1_5

@[reducible] noncomputable def ec91734_1105_1_180 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1105_1_146

@[reducible] noncomputable def ec91734_1105_1_181 :
    Nat :=
  ec91734_1105_1_92 ec91734_1105_1_4

@[reducible] noncomputable def ec91734_1105_1_182 :
    Nat :=
  ec91734_1105_1_155 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_183 :
    Nat :=
  ec91734_1105_1_105 ec91734_1105_1_0

@[reducible] noncomputable def ec91734_1105_1_184 :
    Nat :=
  Nat.mul (nat_lit 1275) ec91734_1105_1_114

@[reducible] noncomputable def ec91734_1105_1_186 :
    Nat :=
  ec91734_1105_1_89 ec91734_1105_1_0

@[reducible] noncomputable def ec91734_1105_1_187 :
    Nat :=
  ec91734_1105_1_106 ec91734_1105_1_10

@[reducible] noncomputable def ec91734_1105_1_188 :
    Nat :=
  ec91734_1105_1_108 ec91734_1105_1_11

@[reducible] noncomputable def ec91734_1105_1_190 :
    Nat :=
  Nat.mul (nat_lit 297) ec91734_1105_1_123

@[reducible] noncomputable def ec91734_1105_1_191 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_1105_1_142

@[reducible] noncomputable def ec91734_1105_1_194 :
    Nat :=
  ec91734_1105_1_153 (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_195 :
    Nat :=
  ec91734_1105_1_112 ec91734_1105_1_14

@[reducible] noncomputable def ec91734_1105_1_197 :
    Nat :=
  Nat.mul (nat_lit 1275) ec91734_1105_1_120

@[reducible] noncomputable def ec91734_1105_1_198 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_1105_1_126

@[reducible] noncomputable def ec91734_1105_1_199 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec91734_1105_1_152

@[reducible] noncomputable def ec91734_1105_1_200 :
    Nat → Nat :=
  Nat.add ec91734_1105_1_175

@[reducible] noncomputable def ec91734_1105_1_201 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7999999)) ec91734_1105_1_143

@[reducible] noncomputable def ec91734_1105_1_202 :
    Nat → Nat :=
  Nat.add ec91734_1105_1_197

@[reducible] noncomputable def ec91734_1105_1_203 :
    Nat :=
  ec91734_1105_1_91 ec91734_1105_1_54

@[reducible] noncomputable def ec91734_1105_1_204 :
    Nat :=
  Nat.mul (nat_lit 1275) ec91734_1105_1_165

@[reducible] noncomputable def ec91734_1105_1_206 :
    Nat :=
  ec91734_1105_1_155 ec91734_1105_1_17

@[reducible] noncomputable def ec91734_1105_1_207 :
    Nat :=
  ec91734_1105_1_112 ec91734_1105_1_54

@[reducible] noncomputable def ec91734_1105_1_208 :
    Nat :=
  ec91734_1105_1_103 ec91734_1105_1_43

@[reducible] noncomputable def ec91734_1105_1_209 :
    Nat :=
  ec91734_1105_1_92 ec91734_1105_1_47

@[reducible] noncomputable def ec91734_1105_1_210 :
    Nat :=
  ec91734_1105_1_111 ec91734_1105_1_47

@[reducible] noncomputable def ec91734_1105_1_211 :
    Nat :=
  Nat.mul (nat_lit 3) ec91734_1105_1_165

@[reducible] noncomputable def ec91734_1105_1_212 :
    Nat :=
  ec91734_1105_1_97 ec91734_1105_1_41

@[reducible] noncomputable def ec91734_1105_1_213 :
    Nat :=
  ec91734_1105_1_89 ec91734_1105_1_52

@[reducible] noncomputable def ec91734_1105_1_214 :
    Nat :=
  ec91734_1105_1_105 ec91734_1105_1_52

@[reducible] noncomputable def ec91734_1105_1_215 :
    Nat :=
  ec91734_1105_1_107 ec91734_1105_1_39

@[reducible] noncomputable def ec91734_1105_1_216 :
    Nat :=
  ec91734_1105_1_108 ec91734_1105_1_39

@[reducible] noncomputable def ec91734_1105_1_217 :
    Nat :=
  Nat.mul (nat_lit 8) ec91734_1105_1_162

@[reducible] noncomputable def ec91734_1105_1_218 :
    Nat :=
  ec91734_1105_1_153 ec91734_1105_1_17

@[reducible] noncomputable def ec91734_1105_1_219 :
    Nat :=
  ec91734_1105_1_110 ec91734_1105_1_49

@[reducible] noncomputable def ec91734_1105_1_220 :
    Nat :=
  ec91734_1105_1_156 ec91734_1105_1_12

@[reducible] noncomputable def ec91734_1105_1_221 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_1105_1_163

@[reducible] noncomputable def ec91734_1105_1_222 :
    Nat :=
  ec91734_1105_1_106 ec91734_1105_1_50

@[reducible] noncomputable def ec91734_1105_1_223 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1105_1_176

@[reducible] noncomputable def ec91734_1105_1_224 :
    Nat :=
  ec91734_1105_1_98 ec91734_1105_1_43

@[reducible] noncomputable def ec91734_1105_1_225 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_1105_1_186

@[reducible] noncomputable def ec91734_1105_1_226 :
    Nat :=
  Nat.mul (nat_lit 891) ec91734_1105_1_182

@[reducible] noncomputable def ec91734_1105_1_227 :
    Nat :=
  ec91734_1105_1_154 ec91734_1105_1_12

@[reducible] noncomputable def ec91734_1105_1_228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1466)) ec91734_1105_1_180

@[reducible] noncomputable def ec91734_1105_1_229 :
    Nat :=
  Nat.mul (nat_lit 128) ec91734_1105_1_210

@[reducible] noncomputable def ec91734_1105_1_230 :
    Nat :=
  ec91734_1105_1_155 ec91734_1105_1_51

@[reducible] noncomputable def ec91734_1105_1_231 :
    Nat :=
  ec91734_1105_1_156 ec91734_1105_1_44

@[reducible] noncomputable def ec91734_1105_1_232 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_1105_1_224

@[reducible] noncomputable def ec91734_1105_1_233 :
    Nat :=
  ec91734_1105_1_153 ec91734_1105_1_51

@[reducible] noncomputable def ec91734_1105_1_234 :
    Nat :=
  Nat.mul (nat_lit 3) ec91734_1105_1_215

@[reducible] noncomputable def ec91734_1105_1_235 :
    Nat :=
  ec91734_1105_1_154 ec91734_1105_1_44

@[reducible] noncomputable def ec91734_1105_1_236 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_1105_1_203

@[reducible] noncomputable def ec91734_1105_1_237 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_1105_1_208

@[reducible] noncomputable def ec91734_1105_1_238 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_1105_1_214

@[reducible] noncomputable def ec91734_1105_1_239 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_1105_1_209

@[reducible] noncomputable def ec91734_1105_1_240 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_223

@[reducible] noncomputable def ec91734_1105_1_241 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_1105_1_233

@[reducible] noncomputable def ec91734_1105_1_242 :
    Nat :=
  ec91734_1105_1_153 ec91734_1105_1_78

@[reducible] noncomputable def ec91734_1105_1_243 :
    Nat :=
  ec91734_1105_1_154 ec91734_1105_1_72

@[reducible] noncomputable def ec91734_1105_1_244 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_1105_1_235

@[reducible] noncomputable def ec91734_1105_1_245 :
    Nat :=
  ec91734_1105_1_156 ec91734_1105_1_72

@[reducible] noncomputable def ec91734_1105_1_246 :
    Nat :=
  ec91734_1105_1_155 ec91734_1105_1_78

@[reducible] noncomputable def ec91734_1105_1_247 :
    Nat :=
  Nat.add ec91734_1105_1_139 ec91734_1105_1_117

@[reducible] noncomputable def ec91734_1105_1_248 :
    Nat :=
  Nat.add ec91734_1105_1_127 ec91734_1105_1_150

@[reducible] noncomputable def ec91734_1105_1_252 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_1105_1_246

@[reducible] noncomputable def ec91734_1105_1_259 :
    Nat :=
  Nat.add ec91734_1105_1_147 ec91734_1105_1_183

@[reducible] noncomputable def ec91734_1105_1_260 :
    Nat :=
  Nat.add ec91734_1105_1_177 ec91734_1105_1_128

@[reducible] noncomputable def ec91734_1105_1_263 :
    Nat :=
  Nat.add ec91734_1105_1_136 ec91734_1105_1_216

@[reducible] noncomputable def ec91734_1105_1_264 :
    Nat :=
  Nat.add ec91734_1105_1_144 ec91734_1105_1_219

@[reducible] noncomputable def ec91734_1105_1_265 :
    Nat :=
  Nat.add ec91734_1105_1_198 ec91734_1105_1_187

@[reducible] noncomputable def ec91734_1105_1_268 :
    Nat :=
  Nat.add ec91734_1105_1_129 ec91734_1105_1_212

@[reducible] noncomputable def ec91734_1105_1_269 :
    Nat :=
  Nat.add ec91734_1105_1_191 ec91734_1105_1_169

@[reducible] noncomputable def ec91734_1105_1_271 :
    Nat :=
  Nat.add ec91734_1105_1_201 ec91734_1105_1_164

@[reducible] noncomputable def ec91734_1105_1_273 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec91734_1105_1_259

@[reducible] noncomputable def ec91734_1105_1_275 :
    Nat :=
  Nat.add ec91734_1105_1_207 ec91734_1105_1_163

@[reducible] noncomputable def ec91734_1105_1_276 :
    Nat :=
  ec91734_1105_1_200 ec91734_1105_1_208

@[reducible] noncomputable def ec91734_1105_1_277 :
    Nat :=
  Nat.add ec91734_1105_1_195 ec91734_1105_1_203

@[reducible] noncomputable def ec91734_1105_1_278 :
    Nat :=
  ec91734_1105_1_202 ec91734_1105_1_221

@[reducible] noncomputable def ec91734_1105_1_279 :
    Nat :=
  ec91734_1105_1_200 ec91734_1105_1_224

@[reducible] noncomputable def ec91734_1105_1_281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec91734_1105_1_263

@[reducible] noncomputable def ec91734_1105_1_282 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec91734_1105_1_265

@[reducible] noncomputable def ec91734_1105_1_283 :
    Nat :=
  ec91734_1105_1_202 ec91734_1105_1_236

@[reducible] noncomputable def ec91734_1105_1_284 :
    Nat :=
  Nat.add ec91734_1105_1_239 ec91734_1105_1_167

@[reducible] noncomputable def ec91734_1105_1_285 :
    Nat :=
  Nat.add ec91734_1105_1_234 ec91734_1105_1_188

@[reducible] noncomputable def ec91734_1105_1_286 :
    Nat :=
  Nat.add ec91734_1105_1_217 ec91734_1105_1_222

theorem ec91734_1105_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_1105_1_262) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_1105_1_262 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_lo P)

@[reducible] noncomputable def ec91734_1105_1_289 :
    Nat :=
  Nat.add ec91734_1105_1_232 ec91734_1105_1_157

@[reducible] noncomputable def ec91734_1105_1_290 :
    Nat :=
  Nat.add ec91734_1105_1_157 ec91734_1105_1_237

@[reducible] noncomputable def ec91734_1105_1_292 :
    Nat :=
  Nat.add ec91734_1105_1_190 ec91734_1105_1_229

@[reducible] noncomputable def ec91734_1105_1_293 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_275

@[reducible] noncomputable def ec91734_1105_1_294 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_277

@[reducible] noncomputable def ec91734_1105_1_295 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_279

@[reducible] noncomputable def ec91734_1105_1_296 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_276

@[reducible] noncomputable def ec91734_1105_1_298 :
    Nat :=
  Nat.add ec91734_1105_1_225 ec91734_1105_1_238

@[reducible] noncomputable def ec91734_1105_1_299 :
    Nat :=
  Nat.add ec91734_1105_1_182 ec91734_1105_1_242

theorem ec91734_1105_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec91734_1105_1_249 (ec91734_1105_1_37 P)) (ec91734_1105_1_37 P) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_1105_1_249 (ec91734_1105_1_37 P) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))

@[reducible] noncomputable def ec91734_1105_1_301 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec91734_1105_1_292

@[reducible] noncomputable def ec91734_1105_1_302 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec91734_1105_1_284

@[reducible] noncomputable def ec91734_1105_1_304 :
    Nat :=
  Nat.add ec91734_1105_1_211 ec91734_1105_1_243

@[reducible] noncomputable def ec91734_1105_1_308 :
    Nat :=
  Nat.add ec91734_1105_1_204 ec91734_1105_1_244

@[reducible] noncomputable def ec91734_1105_1_309 :
    Nat :=
  Nat.add ec91734_1105_1_226 ec91734_1105_1_241

@[reducible] noncomputable def ec91734_1105_1_310 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 383)) ec91734_1105_1_299

theorem ec91734_1105_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec91734_1105_1_306 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec91734_1105_1_306 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1105_1_306 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_1105_1_306 P))) (And (@LT.lt.{0} Real Real.instLT (ec91734_1105_1_306 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec91734_1105_1_306 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1105_1_306 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_1105_1_306 P))) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_306 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec91734_1105_1_306 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec91734_1105_1_306 P)

@[reducible] noncomputable def ec91734_1105_1_313 :
    Nat :=
  Nat.add ec91734_1105_1_231 ec91734_1105_1_245

@[reducible] noncomputable def ec91734_1105_1_316 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_304

@[reducible] noncomputable def ec91734_1105_1_318 :
    Nat :=
  Nat.add ec91734_1105_1_252 ec91734_1105_1_230

@[reducible] noncomputable def ec91734_1105_1_319 :
    Nat :=
  Nat.add ec91734_1105_1_268 ec91734_1105_1_173

@[reducible] noncomputable def ec91734_1105_1_320 :
    Nat :=
  Nat.add ec91734_1105_1_179 ec91734_1105_1_264

theorem ec91734_1105_1_324 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303

theorem ec91734_1105_1_326 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307

theorem ec91734_1105_1_327 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307

theorem ec91734_1105_1_328 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303

theorem ec91734_1105_1_329 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 ec91734_1105_1_70 ec91734_1105_1_303 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303

theorem ec91734_1105_1_330 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 ec91734_1105_1_74 ec91734_1105_1_307 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307

theorem ec91734_1105_1_331 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307

theorem ec91734_1105_1_332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303

theorem ec91734_1105_1_335 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_1105_1_325

theorem ec91734_1105_1_336 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_325 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_325 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_1105_1_325

theorem ec91734_1105_1_337 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_325 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_1105_1_325

@[reducible] noncomputable def ec91734_1105_1_338 :
    Nat :=
  Nat.add ec91734_1105_1_228 ec91734_1105_1_296

@[reducible] noncomputable def ec91734_1105_1_341 :
    Nat :=
  Nat.add ec91734_1105_1_289 ec91734_1105_1_240

@[reducible] noncomputable def ec91734_1105_1_345 :
    Nat :=
  Nat.add ec91734_1105_1_313 ec91734_1105_1_227

theorem ec91734_1105_1_346 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334 ec91734_1105_1_33 ec91734_1105_1_334 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334

theorem ec91734_1105_1_348 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334

theorem ec91734_1105_1_350 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334

@[reducible] noncomputable def ec91734_1105_1_352 :
    Nat :=
  Nat.add ec91734_1105_1_318 ec91734_1105_1_218

@[reducible] noncomputable def ec91734_1105_1_353 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_345

@[reducible] noncomputable def ec91734_1105_1_355 :
    Nat :=
  ec91734_1105_1_22 ec91734_1105_1_352

theorem ec91734_1105_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec91734_1105_1_56 (ec91734_1105_1_342 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1105_1_56 (ec91734_1105_1_342 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec91734_1105_1_56 (ec91734_1105_1_342 P)

theorem ec91734_1105_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P) ec91734_1105_1_42 (ec91734_1105_1_343 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P)

theorem ec91734_1105_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_42 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P)

theorem ec91734_1105_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_42 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P)

theorem ec91734_1105_1_364 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 ec91734_1105_1_134 ec91734_1105_1_340 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340

theorem ec91734_1105_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_360 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_360 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1105_1_360 P)

theorem ec91734_1105_1_366 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340

theorem ec91734_1105_1_367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340

theorem ec91734_1105_1_368 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340

theorem ec91734_1105_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_360 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_360 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_360 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_360 P)

theorem ec91734_1105_1_370 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_363 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_363 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_363 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_1105_1_363

theorem ec91734_1105_1_371 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_1105_1_363

theorem ec91734_1105_1_372 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_363 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_363 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91734_1105_1_363

theorem ec91734_1105_1_373 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_363 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_363 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_1105_1_363

theorem ec91734_1105_1_374 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_363 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_1105_1_363

theorem ec91734_1105_1_376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347

theorem ec91734_1105_1_377 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347

theorem ec91734_1105_1_379 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 ec91734_1105_1_87 ec91734_1105_1_347 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347

theorem ec91734_1105_1_380 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347

theorem ec91734_1105_1_381 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_378 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_1105_1_378

theorem ec91734_1105_1_382 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_378 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_378 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91734_1105_1_378

theorem ec91734_1105_1_383 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_1105_1_378

theorem ec91734_1105_1_388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357 d t :=
  ec91734_1105_1_130 ec91734_1105_1_357

theorem ec91734_1105_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_80 d) :=
  ec91734_1105_1_132 ec91734_1105_1_357

theorem ec91734_1105_1_391 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_80 d) :=
  ec91734_1105_1_133 ec91734_1105_1_357

theorem ec91734_1105_1_392 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357 ec91734_1105_1_80 ec91734_1105_1_357 :=
  ec91734_1105_1_131 ec91734_1105_1_357

theorem ec91734_1105_1_394 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_393 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_1105_1_393

theorem ec91734_1105_1_395 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_1105_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_1105_1_393

theorem ec91734_1105_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_80 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_132 (ec91734_1105_1_375 P)

theorem ec91734_1105_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_80 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_133 (ec91734_1105_1_375 P)

theorem ec91734_1105_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_130 (ec91734_1105_1_375 P)

theorem ec91734_1105_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P) ec91734_1105_1_80 (ec91734_1105_1_375 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_131 (ec91734_1105_1_375 P)

theorem ec91734_1105_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_399 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_1105_1_399 P)

theorem ec91734_1105_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_399 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_399 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1105_1_399 P)

theorem ec91734_1105_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1105_1_399 P)

theorem ec91734_1105_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32000036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32000036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32000036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_67 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P)

theorem ec91734_1105_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32000036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32000036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32000036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P)

theorem ec91734_1105_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32000036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32000036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32000036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_67 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P)

theorem ec91734_1105_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) ec91734_1105_1_67 (ec91734_1105_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P)

theorem ec91734_1105_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_407 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_407 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1105_1_407 P)

theorem ec91734_1105_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) ec91734_1105_1_68 (ec91734_1105_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_121 (ec91734_1105_1_401 P)

theorem ec91734_1105_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_148 (ec91734_1105_1_401 P)

theorem ec91734_1105_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_68 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_122 (ec91734_1105_1_401 P)

theorem ec91734_1105_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_68 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_118 (ec91734_1105_1_401 P)

theorem ec91734_1105_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1105_1_420 P)

theorem ec91734_1105_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1105_1_420 P)

theorem ec91734_1105_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_1105_1_420 P)

theorem ec91734_1105_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_420 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_1105_1_420 P)

theorem ec91734_1105_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_420 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1105_1_420 P)

theorem ec91734_1105_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_420 P)

@[reducible] noncomputable def ec91734_1105_1_428 :
    Nat :=
  Nat.add ec91734_1105_1_309 ec91734_1105_1_355

@[reducible] noncomputable def ec91734_1105_1_429 :
    Nat :=
  Nat.add ec91734_1105_1_316 ec91734_1105_1_353

theorem ec91734_1105_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6636) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_149 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P)

theorem ec91734_1105_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6636) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P)

theorem ec91734_1105_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6636) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_149 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P)

theorem ec91734_1105_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) ec91734_1105_1_149 (ec91734_1105_1_416 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P)

theorem ec91734_1105_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_1105_1_433 P)

theorem ec91734_1105_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1105_1_433 P)

theorem ec91734_1105_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1105_1_433 P)

theorem ec91734_1105_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1105_1_433 P)

theorem ec91734_1105_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_433 P)

theorem ec91734_1105_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_148 (ec91734_1105_1_440 P)

theorem ec91734_1105_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) ec91734_1105_1_68 (ec91734_1105_1_440 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_121 (ec91734_1105_1_440 P)

theorem ec91734_1105_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_68 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_122 (ec91734_1105_1_440 P)

theorem ec91734_1105_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6380) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6380) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6380) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_68 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_118 (ec91734_1105_1_440 P)

theorem ec91734_1105_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_445 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_445 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_1105_1_445 P)

theorem ec91734_1105_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1105_1_56) ec91734_1105_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1105_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_1105_1_56)) (Nat.mul n ec91734_1105_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_438 P ec91734_1105_1_56 ec91734_1105_1_165

theorem ec91734_1105_1_448 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 ec91734_1105_1_47 ec91734_1105_1_253 :=
  ec91734_1105_1_331 ec91734_1105_1_47 ec91734_1105_1_31 ec91734_1105_1_253 ec91734_1105_1_330

theorem ec91734_1105_1_449 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 ec91734_1105_1_39 ec91734_1105_1_254 :=
  ec91734_1105_1_324 ec91734_1105_1_39 ec91734_1105_1_25 ec91734_1105_1_254 ec91734_1105_1_329

theorem ec91734_1105_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec91734_1105_1_344 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec91734_1105_1_315 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_1105_1_344 P) (ec91734_1105_1_315 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_1105_1_56 (ec91734_1105_1_315 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

theorem ec91734_1105_1_454 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334 ec91734_1105_1_2 ec91734_1105_1_170 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334 ec91734_1105_1_2 ec91734_1105_1_280 ec91734_1105_1_170 ec91734_1105_1_346

theorem ec91734_1105_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P)

theorem ec91734_1105_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P)

theorem ec91734_1105_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) ec91734_1105_1_69 (ec91734_1105_1_451 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P)

theorem ec91734_1105_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) ec91734_1105_1_83 (ec91734_1105_1_452 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P)

theorem ec91734_1105_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P)

theorem ec91734_1105_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P)

theorem ec91734_1105_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_83 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P)

theorem ec91734_1105_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_83 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P)

theorem ec91734_1105_1_465 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 ec91734_1105_1_78 ec91734_1105_1_305 :=
  ec91734_1105_1_368 ec91734_1105_1_78 ec91734_1105_1_25 ec91734_1105_1_305 ec91734_1105_1_364

theorem ec91734_1105_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P) ec91734_1105_1_6 ec91734_1105_1_168 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P) ec91734_1105_1_6 (ec91734_1105_1_306 P) ec91734_1105_1_168 (ec91734_1105_1_359 P)

theorem ec91734_1105_1_467 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 ec91734_1105_1_52 ec91734_1105_1_322 :=
  ec91734_1105_1_380 ec91734_1105_1_52 ec91734_1105_1_31 ec91734_1105_1_322 ec91734_1105_1_379

theorem ec91734_1105_1_468 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 ec91734_1105_1_11 ec91734_1105_1_196 :=
  ec91734_1105_1_324 ec91734_1105_1_11 ec91734_1105_1_32 ec91734_1105_1_196 ec91734_1105_1_449

theorem ec91734_1105_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 ec91734_1105_1_4 ec91734_1105_1_193 :=
  ec91734_1105_1_331 ec91734_1105_1_4 ec91734_1105_1_28 ec91734_1105_1_193 ec91734_1105_1_448

theorem ec91734_1105_1_470 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357 ec91734_1105_1_54 ec91734_1105_1_255 :=
  ec91734_1105_1_388 ec91734_1105_1_54 ec91734_1105_1_288 ec91734_1105_1_255 ec91734_1105_1_392

theorem ec91734_1105_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P) ec91734_1105_1_54 (ec91734_1105_1_266 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_398 P ec91734_1105_1_54 ec91734_1105_1_288 (ec91734_1105_1_266 P) (ec91734_1105_1_400 P)

theorem ec91734_1105_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) ec91734_1105_1_50 (ec91734_1105_1_257 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_408 P ec91734_1105_1_50 (ec91734_1105_1_306 P) (ec91734_1105_1_257 P) (ec91734_1105_1_410 P)

theorem ec91734_1105_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) ec91734_1105_1_43 ec91734_1105_1_274 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_418 P ec91734_1105_1_43 (ec91734_1105_1_321 P) ec91734_1105_1_274 (ec91734_1105_1_417 P)

theorem ec91734_1105_1_474 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 ec91734_1105_1_51 ec91734_1105_1_256 :=
  ec91734_1105_1_368 ec91734_1105_1_51 ec91734_1105_1_28 ec91734_1105_1_256 ec91734_1105_1_465

theorem ec91734_1105_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) ec91734_1105_1_72 (ec91734_1105_1_389 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_431 P ec91734_1105_1_72 ec91734_1105_1_32 (ec91734_1105_1_389 P) (ec91734_1105_1_434 P)

theorem ec91734_1105_1_476 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 ec91734_1105_1_0 ec91734_1105_1_185 :=
  ec91734_1105_1_380 ec91734_1105_1_0 ec91734_1105_1_258 ec91734_1105_1_185 ec91734_1105_1_467

theorem ec91734_1105_1_477 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 ec91734_1105_1_357 ec91734_1105_1_14 ec91734_1105_1_160 :=
  ec91734_1105_1_388 ec91734_1105_1_14 ec91734_1105_1_27 ec91734_1105_1_160 ec91734_1105_1_470

theorem ec91734_1105_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec91734_1105_1_80 (ec91734_1105_1_375 P) ec91734_1105_1_14 ec91734_1105_1_160 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_398 P ec91734_1105_1_14 (ec91734_1105_1_88 P) ec91734_1105_1_160 (ec91734_1105_1_471 P)

theorem ec91734_1105_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) ec91734_1105_1_10 ec91734_1105_1_189 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_408 P ec91734_1105_1_10 (ec91734_1105_1_37 P) ec91734_1105_1_189 (ec91734_1105_1_472 P)

theorem ec91734_1105_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) ec91734_1105_1_43 (ec91734_1105_1_354 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_441 P ec91734_1105_1_43 (ec91734_1105_1_311 P) (ec91734_1105_1_354 P) (ec91734_1105_1_442 P)

theorem ec91734_1105_1_481 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 ec91734_1105_1_17 ec91734_1105_1_178 :=
  ec91734_1105_1_368 ec91734_1105_1_17 ec91734_1105_1_27 ec91734_1105_1_178 ec91734_1105_1_474

theorem ec91734_1105_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) ec91734_1105_1_21 ec91734_1105_1_161 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_418 P ec91734_1105_1_21 ec91734_1105_1_113 ec91734_1105_1_161 (ec91734_1105_1_473 P)

theorem ec91734_1105_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1105_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_134 (nat_lit 1)) :=
  ec91734_1105_1_367 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) ec91734_1105_1_481

theorem ec91734_1105_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) ec91734_1105_1_44 (ec91734_1105_1_351 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_431 P ec91734_1105_1_44 (ec91734_1105_1_88 P) (ec91734_1105_1_351 P) (ec91734_1105_1_475 P)

theorem ec91734_1105_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) ec91734_1105_1_41 (ec91734_1105_1_415 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_456 P ec91734_1105_1_41 (ec91734_1105_1_344 P) (ec91734_1105_1_415 P) (ec91734_1105_1_457 P)

theorem ec91734_1105_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) ec91734_1105_1_49 (ec91734_1105_1_414 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_460 P ec91734_1105_1_49 (ec91734_1105_1_344 P) (ec91734_1105_1_414 P) (ec91734_1105_1_459 P)

theorem ec91734_1105_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) ec91734_1105_1_21 ec91734_1105_1_161 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_441 P ec91734_1105_1_21 (ec91734_1105_1_321 P) ec91734_1105_1_161 (ec91734_1105_1_480 P)

theorem ec91734_1105_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) ec91734_1105_1_12 ec91734_1105_1_174 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_431 P ec91734_1105_1_12 (ec91734_1105_1_311 P) ec91734_1105_1_174 (ec91734_1105_1_484 P)

theorem ec91734_1105_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) ec91734_1105_1_18 ec91734_1105_1_158 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_456 P ec91734_1105_1_18 (ec91734_1105_1_386 P) ec91734_1105_1_158 (ec91734_1105_1_485 P)

theorem ec91734_1105_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) ec91734_1105_1_5 ec91734_1105_1_172 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_460 P ec91734_1105_1_5 (ec91734_1105_1_386 P) ec91734_1105_1_172 (ec91734_1105_1_486 P)

theorem ec91734_1105_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1105_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1105_1_149 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_430 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6636)) (ec91734_1105_1_488 P)

theorem ec91734_1105_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P)) ec91734_1105_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1105_1_83 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_464 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec91734_1105_1_490 P)

theorem ec91734_1105_1_493 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_280 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec91734_1105_1_33 ec91734_1105_1_334 (Nat.add ec91734_1105_1_199 ec91734_1105_1_248) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_280 (nat_lit 0) (ec91734_1105_1_65 ec91734_1105_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91734_1105_1_349) (ec91734_1105_1_350 ec91734_1105_1_2 ec91734_1105_1_280 ec91734_1105_1_170 ec91734_1105_1_346) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_1105_1_349 ec91734_1105_1_199 ec91734_1105_1_248 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_1105_1_349 ec91734_1105_1_152 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_1105_1_349 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_56 (nat_lit 0) ec91734_1105_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91734_1105_1_349) (ec91734_1105_1_348 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_1105_1_454) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_1105_1_349 ec91734_1105_1_93 ec91734_1105_1_280 ec91734_1105_1_127 ec91734_1105_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_1105_1_349 ec91734_1105_1_56 ec91734_1105_1_82 (nat_lit 1000000) (ec91734_1105_1_350 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_1105_1_454)) (ec91734_1105_1_348 ec91734_1105_1_2 ec91734_1105_1_280 ec91734_1105_1_170 ec91734_1105_1_346) ec91734_1105_1_384))

theorem ec91734_1105_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250 → And (@LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @And.intro (@LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250) (@Classical.byContradiction (@LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P)) fun (h : Not (@LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 32000004) ec91734_1105_1_42 (ec91734_1105_1_343 P) (Nat.add ec91734_1105_1_247 ec91734_1105_1_271) (ec91734_1105_1_369 P ec91734_1105_1_247 ec91734_1105_1_271 Bool.false Bool.true (ec91734_1105_1_365 P ec91734_1105_1_90 (ec91734_1105_1_306 P) ec91734_1105_1_139 ec91734_1105_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1105_1_360 P) ec91734_1105_1_56 ec91734_1105_1_76 (nat_lit 8000000) (ec91734_1105_1_362 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32000004)) (ec91734_1105_1_466 P))) (ec91734_1105_1_361 P ec91734_1105_1_6 (ec91734_1105_1_306 P) ec91734_1105_1_168 (ec91734_1105_1_359 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32000036) ec91734_1105_1_67 (ec91734_1105_1_385 P) (Nat.add ec91734_1105_1_282 ec91734_1105_1_286) ec91734_1105_1_90 (ec91734_1105_1_306 P) (Nat.mul (nat_lit 8000000) ec91734_1105_1_137) (ec91734_1105_1_104 ec91734_1105_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_1105_1_407 P) ec91734_1105_1_56 ec91734_1105_1_137 (nat_lit 8000000) (ec91734_1105_1_409 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32000036)) (ec91734_1105_1_479 P))) (ec91734_1105_1_406 P ec91734_1105_1_50 (ec91734_1105_1_306 P) (ec91734_1105_1_257 P) (ec91734_1105_1_410 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_407 P) ec91734_1105_1_282 ec91734_1105_1_286 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1105_1_407 P) ec91734_1105_1_265 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1105_1_407 P) ec91734_1105_1_93 (ec91734_1105_1_37 P) ec91734_1105_1_198 ec91734_1105_1_187 (ec91734_1105_1_411 P ec91734_1105_1_56 ec91734_1105_1_126 (nat_lit 1000000) (ec91734_1105_1_406 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32000036)) (ec91734_1105_1_479 P))) (ec91734_1105_1_409 P ec91734_1105_1_10 (ec91734_1105_1_37 P) ec91734_1105_1_189 (ec91734_1105_1_472 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec91734_1105_1_93 ec91734_1105_1_280 (ec91734_1105_1_37 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec91734_1105_1_280 ec91734_1105_1_93 ec91734_1105_1_384) (ec91734_1105_1_287 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_1105_1_407 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec91734_1105_1_37 P)) (ec91734_1105_1_306 P) ec91734_1105_1_217 ec91734_1105_1_222 (ec91734_1105_1_411 P (ec91734_1105_1_37 P) ec91734_1105_1_162 (nat_lit 8) (ec91734_1105_1_406 P ec91734_1105_1_10 (ec91734_1105_1_37 P) ec91734_1105_1_189 (ec91734_1105_1_472 P))) (ec91734_1105_1_409 P ec91734_1105_1_50 (ec91734_1105_1_306 P) (ec91734_1105_1_257 P) (ec91734_1105_1_410 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_1105_1_306 P) (ec91734_1105_1_37 P) Bool.false (nat_lit 8) (nat_lit 0) (ec91734_1105_1_300 P)))))) (ec91734_1105_1_369 P ec91734_1105_1_201 ec91734_1105_1_164 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1105_1_360 P) ec91734_1105_1_143 Bool.true (nat_lit 7999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_1105_1_360 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_56 (nat_lit 0) ec91734_1105_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_1105_1_360 P)) (ec91734_1105_1_361 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32000004)) (ec91734_1105_1_466 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec91734_1105_1_365 P (ec91734_1105_1_306 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_135 (nat_lit 0) (ec91734_1105_1_362 P ec91734_1105_1_6 (ec91734_1105_1_306 P) ec91734_1105_1_168 (ec91734_1105_1_359 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_1105_1_360 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_1105_1_306 P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_1105_1_306 P)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_1105_1_315 P) (ec91734_1105_1_312 P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec91734_1105_1_315 P) (ec91734_1105_1_344 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec91734_1105_1_344 P) (ec91734_1105_1_315 P) (ec91734_1105_1_453 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec91734_1105_1_69 (ec91734_1105_1_451 P) (Nat.add ec91734_1105_1_260 ec91734_1105_1_319) (ec91734_1105_1_344 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_1105_1_96 ec91734_1105_1_41) (nat_lit 0) (ec91734_1105_1_455 P ec91734_1105_1_41 (ec91734_1105_1_344 P) (ec91734_1105_1_415 P) (ec91734_1105_1_457 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_1105_1_463 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_463 P) ec91734_1105_1_260 ec91734_1105_1_319 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1105_1_463 P) (ec91734_1105_1_386 P) ec91734_1105_1_56 ec91734_1105_1_177 ec91734_1105_1_128 (ec91734_1105_1_461 P ec91734_1105_1_18 (ec91734_1105_1_386 P) ec91734_1105_1_158 (ec91734_1105_1_485 P)) (ec91734_1105_1_455 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_1105_1_489 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec91734_1105_1_56 (ec91734_1105_1_386 P) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_1105_1_463 P) (ec91734_1105_1_358 P) (ec91734_1105_1_386 P) ec91734_1105_1_268 ec91734_1105_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_1105_1_463 P) ec91734_1105_1_56 (ec91734_1105_1_344 P) ec91734_1105_1_129 ec91734_1105_1_212 (ec91734_1105_1_461 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_1105_1_489 P)) (ec91734_1105_1_461 P ec91734_1105_1_41 (ec91734_1105_1_344 P) (ec91734_1105_1_415 P) (ec91734_1105_1_457 P))) (ec91734_1105_1_455 P ec91734_1105_1_18 (ec91734_1105_1_386 P) ec91734_1105_1_158 (ec91734_1105_1_485 P)) (ec91734_1105_1_356 P)))))))))) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_1105_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_1105_1_393 (Nat.add ec91734_1105_1_278 ec91734_1105_1_294) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_1105_1_393 ec91734_1105_1_278 ec91734_1105_1_294 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91734_1105_1_393 ec91734_1105_1_100 ec91734_1105_1_66 ec91734_1105_1_197 ec91734_1105_1_221 (ec91734_1105_1_395 ec91734_1105_1_56 ec91734_1105_1_120 (nat_lit 1275) (ec91734_1105_1_391 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec91734_1105_1_477)) (ec91734_1105_1_394 ec91734_1105_1_27 ec91734_1105_1_163 (nat_lit 64) (ec91734_1105_1_390 ec91734_1105_1_14 ec91734_1105_1_27 ec91734_1105_1_160 ec91734_1105_1_470)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7148) ec91734_1105_1_134 ec91734_1105_1_340 (Nat.add ec91734_1105_1_310 ec91734_1105_1_428) ec91734_1105_1_100 ec91734_1105_1_66 (Nat.mul (nat_lit 1275) ec91734_1105_1_194) (Nat.mul (nat_lit 64) ec91734_1105_1_206) (ec91734_1105_1_374 ec91734_1105_1_56 ec91734_1105_1_194 (nat_lit 1275) (ec91734_1105_1_366 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) ec91734_1105_1_481)) (ec91734_1105_1_371 ec91734_1105_1_27 ec91734_1105_1_206 (nat_lit 64) (ec91734_1105_1_367 ec91734_1105_1_17 ec91734_1105_1_27 ec91734_1105_1_178 ec91734_1105_1_474)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_1105_1_370 ec91734_1105_1_310 ec91734_1105_1_428 Bool.false Bool.false (ec91734_1105_1_373 ec91734_1105_1_299 Bool.false (nat_lit 383) (ec91734_1105_1_372 ec91734_1105_1_56 ec91734_1105_1_25 ec91734_1105_1_182 ec91734_1105_1_242 ec91734_1105_1_483 (ec91734_1105_1_366 ec91734_1105_1_78 ec91734_1105_1_25 ec91734_1105_1_305 ec91734_1105_1_364) ec91734_1105_1_450)) (ec91734_1105_1_370 ec91734_1105_1_309 ec91734_1105_1_355 Bool.false Bool.false (ec91734_1105_1_372 ec91734_1105_1_95 ec91734_1105_1_60 ec91734_1105_1_226 ec91734_1105_1_241 (ec91734_1105_1_371 ec91734_1105_1_56 ec91734_1105_1_182 (nat_lit 891) ec91734_1105_1_483) (ec91734_1105_1_374 ec91734_1105_1_28 ec91734_1105_1_233 (nat_lit 64) (ec91734_1105_1_366 ec91734_1105_1_51 ec91734_1105_1_28 ec91734_1105_1_256 ec91734_1105_1_465)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 10712) ec91734_1105_1_74 ec91734_1105_1_307 (Nat.add ec91734_1105_1_301 ec91734_1105_1_302) ec91734_1105_1_95 ec91734_1105_1_60 (Nat.mul (nat_lit 891) ec91734_1105_1_125) (Nat.mul (nat_lit 64) ec91734_1105_1_181) (ec91734_1105_1_337 ec91734_1105_1_56 ec91734_1105_1_125 (nat_lit 891) (ec91734_1105_1_326 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10712)) ec91734_1105_1_469)) (ec91734_1105_1_335 ec91734_1105_1_28 ec91734_1105_1_181 (nat_lit 64) (ec91734_1105_1_327 ec91734_1105_1_4 ec91734_1105_1_28 ec91734_1105_1_193 ec91734_1105_1_448)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_1105_1_325 ec91734_1105_1_301 ec91734_1105_1_302 Bool.false Bool.false (ec91734_1105_1_336 ec91734_1105_1_292 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91734_1105_1_325 ec91734_1105_1_94 ec91734_1105_1_58 ec91734_1105_1_190 ec91734_1105_1_229 (ec91734_1105_1_335 ec91734_1105_1_56 ec91734_1105_1_123 (nat_lit 297) (ec91734_1105_1_327 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10712)) ec91734_1105_1_469)) (ec91734_1105_1_337 ec91734_1105_1_31 ec91734_1105_1_210 (nat_lit 128) (ec91734_1105_1_326 ec91734_1105_1_47 ec91734_1105_1_31 ec91734_1105_1_253 ec91734_1105_1_330)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec91734_1105_1_87 ec91734_1105_1_347 (Nat.add ec91734_1105_1_273 ec91734_1105_1_298) ec91734_1105_1_94 ec91734_1105_1_58 (Nat.mul (nat_lit 297) ec91734_1105_1_145) (Nat.mul (nat_lit 128) ec91734_1105_1_213) (ec91734_1105_1_381 ec91734_1105_1_56 ec91734_1105_1_145 (nat_lit 297) (ec91734_1105_1_376 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec91734_1105_1_476)) (ec91734_1105_1_383 ec91734_1105_1_31 ec91734_1105_1_213 (nat_lit 128) (ec91734_1105_1_377 ec91734_1105_1_52 ec91734_1105_1_31 ec91734_1105_1_322 ec91734_1105_1_379)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_1105_1_378 ec91734_1105_1_273 ec91734_1105_1_298 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_1105_1_378 ec91734_1105_1_259 Bool.false (nat_lit 593) (ec91734_1105_1_382 ec91734_1105_1_56 ec91734_1105_1_258 ec91734_1105_1_147 ec91734_1105_1_183 (ec91734_1105_1_377 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec91734_1105_1_476) (ec91734_1105_1_376 ec91734_1105_1_0 ec91734_1105_1_258 ec91734_1105_1_185 ec91734_1105_1_467) ec91734_1105_1_387)) (ec91734_1105_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_1105_1_258) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_1105_1_31) ec91734_1105_1_225 ec91734_1105_1_238 (ec91734_1105_1_383 ec91734_1105_1_258 ec91734_1105_1_186 (nat_lit 594) (ec91734_1105_1_377 ec91734_1105_1_0 ec91734_1105_1_258 ec91734_1105_1_185 ec91734_1105_1_467)) (ec91734_1105_1_381 ec91734_1105_1_31 ec91734_1105_1_214 (nat_lit 256) (ec91734_1105_1_376 ec91734_1105_1_52 ec91734_1105_1_31 ec91734_1105_1_322 ec91734_1105_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1))))) (ec91734_1105_1_336 ec91734_1105_1_284 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_1105_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_1105_1_31) ec91734_1105_1_28 ec91734_1105_1_239 ec91734_1105_1_167 (ec91734_1105_1_335 ec91734_1105_1_31 ec91734_1105_1_209 (nat_lit 6) (ec91734_1105_1_327 ec91734_1105_1_47 ec91734_1105_1_31 ec91734_1105_1_253 ec91734_1105_1_330)) (ec91734_1105_1_326 ec91734_1105_1_4 ec91734_1105_1_28 ec91734_1105_1_193 ec91734_1105_1_448) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))))) (ec91734_1105_1_373 ec91734_1105_1_352 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_1105_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1105_1_64 ec91734_1105_1_28) ec91734_1105_1_27 ec91734_1105_1_318 ec91734_1105_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec91734_1105_1_363 ec91734_1105_1_64 ec91734_1105_1_28 ec91734_1105_1_252 ec91734_1105_1_230 (ec91734_1105_1_371 ec91734_1105_1_25 ec91734_1105_1_246 (nat_lit 6) (ec91734_1105_1_367 ec91734_1105_1_78 ec91734_1105_1_25 ec91734_1105_1_305 ec91734_1105_1_364)) (ec91734_1105_1_367 ec91734_1105_1_51 ec91734_1105_1_28 ec91734_1105_1_256 ec91734_1105_1_465)) (ec91734_1105_1_366 ec91734_1105_1_17 ec91734_1105_1_27 ec91734_1105_1_178 ec91734_1105_1_474) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_1105_1_393 ec91734_1105_1_277 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_1105_1_393 ec91734_1105_1_27 ec91734_1105_1_288 ec91734_1105_1_195 ec91734_1105_1_203 (ec91734_1105_1_391 ec91734_1105_1_14 ec91734_1105_1_27 ec91734_1105_1_160 ec91734_1105_1_470) (ec91734_1105_1_390 ec91734_1105_1_54 ec91734_1105_1_288 ec91734_1105_1_255 ec91734_1105_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec91734_1105_1_280 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_1105_1_267)))

theorem ec91734_1105_1_496 :
    @LE.le.{0} Real Real.instLE ec91734_1105_1_100 ec91734_1105_1_297 :=
  ec91734_1105_1_140 ec91734_1105_1_357 (Nat.add ec91734_1105_1_278 ec91734_1105_1_294) ec91734_1105_1_100 ec91734_1105_1_297 ec91734_1105_1_184 (Nat.mul (nat_lit 64) ec91734_1105_1_207) (ec91734_1105_1_394 ec91734_1105_1_56 ec91734_1105_1_114 (nat_lit 1275) (ec91734_1105_1_390 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec91734_1105_1_477)) (ec91734_1105_1_395 ec91734_1105_1_288 ec91734_1105_1_207 (nat_lit 64) (ec91734_1105_1_391 ec91734_1105_1_54 ec91734_1105_1_288 ec91734_1105_1_255 ec91734_1105_1_392)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec91734_1105_1_495

theorem ec91734_1105_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_399 P) (Nat.add ec91734_1105_1_197 ec91734_1105_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_403 P ec91734_1105_1_100 ec91734_1105_1_297 ec91734_1105_1_197 ec91734_1105_1_236 (ec91734_1105_1_404 P ec91734_1105_1_56 ec91734_1105_1_120 (nat_lit 1275) (ec91734_1105_1_397 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec91734_1105_1_478 P))) (ec91734_1105_1_402 P ec91734_1105_1_288 ec91734_1105_1_203 (nat_lit 64) (ec91734_1105_1_396 P ec91734_1105_1_54 ec91734_1105_1_288 (ec91734_1105_1_266 P) (ec91734_1105_1_400 P))) ec91734_1105_1_496

theorem ec91734_1105_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_399 P) ec91734_1105_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_399 P) (Nat.add ec91734_1105_1_283 ec91734_1105_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_399 P) ec91734_1105_1_283 ec91734_1105_1_293 Bool.false Bool.false (ec91734_1105_1_497 P)

theorem ec91734_1105_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_399 P) (Nat.add ec91734_1105_1_283 ec91734_1105_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_498 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1105_1_399 P) ec91734_1105_1_275 Bool.false (nat_lit 63) (ec91734_1105_1_403 P ec91734_1105_1_288 (ec91734_1105_1_88 P) ec91734_1105_1_207 ec91734_1105_1_163 (ec91734_1105_1_397 P ec91734_1105_1_54 ec91734_1105_1_288 (ec91734_1105_1_266 P) (ec91734_1105_1_400 P)) (ec91734_1105_1_396 P ec91734_1105_1_14 (ec91734_1105_1_88 P) ec91734_1105_1_160 (ec91734_1105_1_471 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec91734_1105_1_280 (ec91734_1105_1_37 P) (ec91734_1105_1_287 P) ec91734_1105_1_493)))

theorem ec91734_1105_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec91734_1105_1_100 (ec91734_1105_1_116 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_140 (ec91734_1105_1_375 P) (Nat.add ec91734_1105_1_283 ec91734_1105_1_293) ec91734_1105_1_100 (ec91734_1105_1_116 P) ec91734_1105_1_184 (Nat.mul (nat_lit 64) ec91734_1105_1_195) (ec91734_1105_1_402 P ec91734_1105_1_56 ec91734_1105_1_114 (nat_lit 1275) (ec91734_1105_1_396 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec91734_1105_1_478 P))) (ec91734_1105_1_404 P (ec91734_1105_1_88 P) ec91734_1105_1_195 (nat_lit 64) (ec91734_1105_1_397 P ec91734_1105_1_14 (ec91734_1105_1_88 P) ec91734_1105_1_160 (ec91734_1105_1_471 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_1105_1_499 P)

theorem ec91734_1105_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) (Nat.add ec91734_1105_1_204 ec91734_1105_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_436 P ec91734_1105_1_100 (ec91734_1105_1_116 P) ec91734_1105_1_204 ec91734_1105_1_244 (ec91734_1105_1_447 P (nat_lit 1275) (ec91734_1105_1_491 P)) (ec91734_1105_1_435 P (ec91734_1105_1_88 P) ec91734_1105_1_235 (nat_lit 64) (ec91734_1105_1_432 P ec91734_1105_1_44 (ec91734_1105_1_88 P) (ec91734_1105_1_351 P) (ec91734_1105_1_475 P))) (ec91734_1105_1_500 P)

theorem ec91734_1105_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) ec91734_1105_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) (Nat.add ec91734_1105_1_308 ec91734_1105_1_429) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_439 P ec91734_1105_1_308 ec91734_1105_1_429 Bool.false Bool.false (ec91734_1105_1_501 P)

theorem ec91734_1105_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_433 P) (Nat.add ec91734_1105_1_308 ec91734_1105_1_429) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_502 P (ec91734_1105_1_439 P ec91734_1105_1_316 ec91734_1105_1_353 Bool.false Bool.false (ec91734_1105_1_437 P ec91734_1105_1_304 Bool.false (nat_lit 63) (ec91734_1105_1_436 P ec91734_1105_1_101 ec91734_1105_1_32 ec91734_1105_1_211 ec91734_1105_1_243 (ec91734_1105_1_447 P (nat_lit 3) (ec91734_1105_1_491 P)) (ec91734_1105_1_432 P ec91734_1105_1_72 ec91734_1105_1_32 (ec91734_1105_1_389 P) (ec91734_1105_1_434 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec91734_1105_1_70 ec91734_1105_1_303 (Nat.add ec91734_1105_1_281 ec91734_1105_1_285) ec91734_1105_1_101 ec91734_1105_1_32 (Nat.mul (nat_lit 3) ec91734_1105_1_151) (ec91734_1105_1_107 ec91734_1105_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_1105_1_333 ec91734_1105_1_56 ec91734_1105_1_151 (nat_lit 3) (ec91734_1105_1_332 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec91734_1105_1_468)) (ec91734_1105_1_328 ec91734_1105_1_11 ec91734_1105_1_32 ec91734_1105_1_196 ec91734_1105_1_449) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_1105_1_333 ec91734_1105_1_281 ec91734_1105_1_285 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_1105_1_333 ec91734_1105_1_263 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91734_1105_1_333 ec91734_1105_1_56 ec91734_1105_1_25 ec91734_1105_1_136 ec91734_1105_1_216 (ec91734_1105_1_328 (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec91734_1105_1_468) (ec91734_1105_1_332 ec91734_1105_1_39 ec91734_1105_1_25 ec91734_1105_1_254 ec91734_1105_1_329) ec91734_1105_1_450)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_1105_1_333 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_1105_1_25) ec91734_1105_1_32 ec91734_1105_1_234 ec91734_1105_1_188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_1105_1_333 ec91734_1105_1_25 ec91734_1105_1_215 (nat_lit 3) (ec91734_1105_1_328 ec91734_1105_1_39 ec91734_1105_1_25 ec91734_1105_1_254 ec91734_1105_1_329)) (ec91734_1105_1_332 ec91734_1105_1_11 ec91734_1105_1_32 ec91734_1105_1_196 ec91734_1105_1_449) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 8) (nat_lit 3) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))))))) (ec91734_1105_1_437 P ec91734_1105_1_345 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_1105_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1105_1_88 P) ec91734_1105_1_32) (ec91734_1105_1_311 P) ec91734_1105_1_313 ec91734_1105_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_1105_1_433 P) (ec91734_1105_1_88 P) ec91734_1105_1_32 ec91734_1105_1_231 ec91734_1105_1_245 (ec91734_1105_1_430 P ec91734_1105_1_44 (ec91734_1105_1_88 P) (ec91734_1105_1_351 P) (ec91734_1105_1_475 P)) (ec91734_1105_1_430 P ec91734_1105_1_72 ec91734_1105_1_32 (ec91734_1105_1_389 P) (ec91734_1105_1_434 P))) (ec91734_1105_1_432 P ec91734_1105_1_12 (ec91734_1105_1_311 P) ec91734_1105_1_174 (ec91734_1105_1_484 P)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec91734_1105_1_306 P) (ec91734_1105_1_37 P) Bool.false (nat_lit 8) (nat_lit 1) (ec91734_1105_1_300 P) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_280 (ec91734_1105_1_37 P) ec91734_1105_1_493 (ec91734_1105_1_287 P))))))

theorem ec91734_1105_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec91734_1105_1_109 (ec91734_1105_1_317 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 6636) ec91734_1105_1_149 (ec91734_1105_1_416 P) (Nat.add ec91734_1105_1_308 ec91734_1105_1_429) ec91734_1105_1_109 (ec91734_1105_1_317 P) (Nat.mul (nat_lit 1467) ec91734_1105_1_171) (Nat.mul (nat_lit 64) ec91734_1105_1_220) (ec91734_1105_1_435 P ec91734_1105_1_56 ec91734_1105_1_171 (nat_lit 1467) (ec91734_1105_1_432 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6636)) (ec91734_1105_1_488 P))) (ec91734_1105_1_438 P (ec91734_1105_1_311 P) ec91734_1105_1_220 (nat_lit 64) (ec91734_1105_1_430 P ec91734_1105_1_12 (ec91734_1105_1_311 P) ec91734_1105_1_174 (ec91734_1105_1_484 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_1105_1_503 P)

theorem ec91734_1105_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_445 P) (Nat.add ec91734_1105_1_157 ec91734_1105_1_237) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1105_1_445 P) ec91734_1105_1_109 (ec91734_1105_1_317 P) ec91734_1105_1_157 ec91734_1105_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1105_1_445 P) ec91734_1105_1_56 ec91734_1105_1_138 (nat_lit 1467) (ec91734_1105_1_443 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6380)) (ec91734_1105_1_487 P))) (ec91734_1105_1_446 P (ec91734_1105_1_311 P) ec91734_1105_1_208 (nat_lit 64) (ec91734_1105_1_444 P ec91734_1105_1_43 (ec91734_1105_1_311 P) (ec91734_1105_1_354 P) (ec91734_1105_1_442 P))) (ec91734_1105_1_504 P)

theorem ec91734_1105_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_445 P) ec91734_1105_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_445 P) (Nat.add ec91734_1105_1_290 ec91734_1105_1_295) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_445 P) ec91734_1105_1_290 ec91734_1105_1_295 Bool.false Bool.false (ec91734_1105_1_505 P)

theorem ec91734_1105_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_445 P) (Nat.add ec91734_1105_1_290 ec91734_1105_1_295) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_506 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1105_1_445 P) ec91734_1105_1_279 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_1105_1_445 P) (ec91734_1105_1_321 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1105_1_311 P)) ec91734_1105_1_175 ec91734_1105_1_224 (ec91734_1105_1_443 P ec91734_1105_1_21 (ec91734_1105_1_321 P) ec91734_1105_1_161 (ec91734_1105_1_480 P)) (ec91734_1105_1_443 P ec91734_1105_1_43 (ec91734_1105_1_311 P) (ec91734_1105_1_354 P) (ec91734_1105_1_442 P)) (ec91734_1105_1_312 P).1))

theorem ec91734_1105_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_1105_1_323 P) ec91734_1105_1_124 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_440 P) (Nat.add ec91734_1105_1_290 ec91734_1105_1_295) (ec91734_1105_1_323 P) ec91734_1105_1_124 (Nat.mul (nat_lit 64) ec91734_1105_1_176) ec91734_1105_1_159 (ec91734_1105_1_446 P (ec91734_1105_1_321 P) ec91734_1105_1_176 (nat_lit 64) (ec91734_1105_1_444 P ec91734_1105_1_21 (ec91734_1105_1_321 P) ec91734_1105_1_161 (ec91734_1105_1_480 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_1105_1_445 P) ec91734_1105_1_109 ec91734_1105_1_159 (ec91734_1105_1_446 P ec91734_1105_1_56 ec91734_1105_1_146 (nat_lit 1467) (ec91734_1105_1_444 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6380)) (ec91734_1105_1_487 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_1105_1_507 P)

theorem ec91734_1105_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.add ec91734_1105_1_232 ec91734_1105_1_157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_426 P (ec91734_1105_1_323 P) ec91734_1105_1_124 ec91734_1105_1_232 ec91734_1105_1_157 (ec91734_1105_1_423 P (ec91734_1105_1_321 P) ec91734_1105_1_224 (nat_lit 64) (ec91734_1105_1_419 P ec91734_1105_1_43 (ec91734_1105_1_321 P) ec91734_1105_1_274 (ec91734_1105_1_417 P))) (ec91734_1105_1_423 P ec91734_1105_1_56 ec91734_1105_1_138 (nat_lit 1467) (ec91734_1105_1_419 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6380)) (ec91734_1105_1_482 P))) (ec91734_1105_1_508 P)

theorem ec91734_1105_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) ec91734_1105_1_240 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.add ec91734_1105_1_289 ec91734_1105_1_240) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_427 P ec91734_1105_1_289 ec91734_1105_1_240 Bool.false Bool.false (ec91734_1105_1_509 P)

theorem ec91734_1105_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.add ec91734_1105_1_289 ec91734_1105_1_240) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_510 P (ec91734_1105_1_422 P ec91734_1105_1_223 Bool.false (nat_lit 63) (ec91734_1105_1_426 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_113 (nat_lit 0) ec91734_1105_1_176 (ec91734_1105_1_424 P) (ec91734_1105_1_421 P ec91734_1105_1_21 ec91734_1105_1_113 ec91734_1105_1_161 (ec91734_1105_1_473 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec91734_1105_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))))

theorem ec91734_1105_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) ec91734_1105_1_338 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1105_1_420 P) (Nat.add ec91734_1105_1_341 ec91734_1105_1_338) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_427 P ec91734_1105_1_341 ec91734_1105_1_338 Bool.false Bool.true (ec91734_1105_1_511 P)

theorem ec91734_1105_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6380) ec91734_1105_1_68 (ec91734_1105_1_401 P) (Nat.add ec91734_1105_1_341 ec91734_1105_1_338) (ec91734_1105_1_512 P (ec91734_1105_1_427 P ec91734_1105_1_228 ec91734_1105_1_296 Bool.true Bool.true (ec91734_1105_1_422 P ec91734_1105_1_180 Bool.true (nat_lit 1466) (ec91734_1105_1_425 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1105_1_56 (nat_lit 0) ec91734_1105_1_146 (ec91734_1105_1_424 P) (ec91734_1105_1_421 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6380)) (ec91734_1105_1_482 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec91734_1105_1_422 P ec91734_1105_1_276 Bool.true (nat_lit 63) (ec91734_1105_1_425 P ec91734_1105_1_113 (ec91734_1105_1_321 P) ec91734_1105_1_175 ec91734_1105_1_208 (ec91734_1105_1_419 P ec91734_1105_1_21 ec91734_1105_1_113 ec91734_1105_1_161 (ec91734_1105_1_473 P)) (ec91734_1105_1_421 P ec91734_1105_1_43 (ec91734_1105_1_321 P) ec91734_1105_1_274 (ec91734_1105_1_417 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 0) ec91734_1105_1_56 (ec91734_1105_1_315 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec91734_1105_1_56 (ec91734_1105_1_344 P) (ec91734_1105_1_315 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec91734_1105_1_83 (ec91734_1105_1_452 P) (Nat.add ec91734_1105_1_269 ec91734_1105_1_320) ec91734_1105_1_56 (ec91734_1105_1_344 P) ec91734_1105_1_144 (ec91734_1105_1_102 ec91734_1105_1_49) (ec91734_1105_1_492 P) (ec91734_1105_1_462 P ec91734_1105_1_49 (ec91734_1105_1_344 P) (ec91734_1105_1_414 P) (ec91734_1105_1_459 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1105_1_458 P) ec91734_1105_1_269 ec91734_1105_1_320 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_1105_1_458 P) ec91734_1105_1_99 (ec91734_1105_1_386 P) ec91734_1105_1_191 ec91734_1105_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1105_1_458 P) ec91734_1105_1_56 ec91734_1105_1_142 (nat_lit 2) (ec91734_1105_1_462 P (nat_lit 1) ec91734_1105_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec91734_1105_1_490 P))) (ec91734_1105_1_464 P ec91734_1105_1_5 (ec91734_1105_1_386 P) ec91734_1105_1_172 (ec91734_1105_1_486 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec91734_1105_1_99 ec91734_1105_1_250 (ec91734_1105_1_386 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec91734_1105_1_250 ec91734_1105_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_1105_1_250 ec91734_1105_1_56 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_1105_1_386 P) ec91734_1105_1_250 h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_1105_1_458 P) (ec91734_1105_1_386 P) (ec91734_1105_1_358 P) ec91734_1105_1_179 ec91734_1105_1_264 (ec91734_1105_1_462 P ec91734_1105_1_5 (ec91734_1105_1_386 P) ec91734_1105_1_172 (ec91734_1105_1_486 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_1105_1_458 P) ec91734_1105_1_56 (ec91734_1105_1_344 P) ec91734_1105_1_144 ec91734_1105_1_219 (ec91734_1105_1_492 P) (ec91734_1105_1_464 P ec91734_1105_1_49 (ec91734_1105_1_344 P) (ec91734_1105_1_414 P) (ec91734_1105_1_459 P))) (ec91734_1105_1_356 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec91734_1105_1_344 P) (ec91734_1105_1_315 P) (ec91734_1105_1_453 P)))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec91734_1105_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250) (ec91734_1105_1_513 P)

theorem ec91734_1105_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_1105_1_494 P (ec91734_1105_1_514 P)

theorem ec91734_1105_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @And.right (@LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250) (ec91734_1105_1_515 P)

theorem ec91734_1105_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @And.left (@LT.lt.{0} Real Real.instLT ec91734_1105_1_56 (ec91734_1105_1_386 P)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_386 P) ec91734_1105_1_250) (ec91734_1105_1_515 P)

theorem ec91734_1105_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE u x → @Exists.{1} Nat fun (n : Nat) ↦ And (@LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring)))) (ec91734_1105_1_386 P) n) (ec91734_1105_1_251 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))))) (ec91734_1105_1_251 u x) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring)))) (ec91734_1105_1_386 P) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (hu : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u) (hx : @LE.le.{0} Real Real.instLE u x) ↦ @exists_nat_pow_near.{0} Real Real.semiring Real.linearOrder Real.instIsStrictOrderedRing Real.instArchimedean (@AddGroup.existsAddOfLE.{0} Real Real.instAddGroup ec91734_1105_1_205) (ec91734_1105_1_251 u x) (ec91734_1105_1_386 P) (@Iff.mpr (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_1105_1_20) (ec91734_1105_1_15 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec91734_1105_1_9)))))))) (ec91734_1105_1_251 u x)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_1105_1_20) u x) (@one_le_div.{0} Real ec91734_1105_1_9 Real.partialOrder ec91734_1105_1_272 x u hu) hx) (ec91734_1105_1_517 P)

theorem ec91734_1105_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE u x → (∀ (w : Nat), And (@LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P w) (ec91734_1105_1_519 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_519 u x) (ec91734_1105_1_413 P (ec91734_1105_1_81 w ec91734_1105_1_53))) → @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec91734_1105_1_85 P u t)) (And (@LE.le.{0} Real Real.instLE x v) (@LE.le.{0} Real Real.instLE v (ec91734_1105_1_291 x)))) → @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec91734_1105_1_85 P u t)) (And (@LE.le.{0} Real Real.instLE x v) (@LE.le.{0} Real Real.instLE v (ec91734_1105_1_291 x))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (hu : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u) (hx : @LE.le.{0} Real Real.instLE u x) ↦ @Exists.casesOn.{1} Nat (fun (n : Nat) ↦ And (@LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P n) (ec91734_1105_1_519 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_519 u x) (ec91734_1105_1_413 P (ec91734_1105_1_81 n ec91734_1105_1_53)))) (fun (x_1 : @Exists.{1} Nat fun (n : Nat) ↦ And (@LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P n) (ec91734_1105_1_251 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_251 u x) (ec91734_1105_1_413 P (ec91734_1105_1_81 n ec91734_1105_1_53)))) ↦ @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec91734_1105_1_85 P u t)) (And (@LE.le.{0} Real Real.instLE x v) (@LE.le.{0} Real Real.instLE v (ec91734_1105_1_291 x)))) (ec91734_1105_1_518 P u x hu hx)

theorem ec91734_1105_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → ∀ (t : Nat), And (@LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P t) (ec91734_1105_1_251 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_251 u x) (ec91734_1105_1_413 P (ec91734_1105_1_81 t ec91734_1105_1_53))) → @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec91734_1105_1_521 P u t)) (And (@LE.le.{0} Real Real.instLE x v) (@LE.le.{0} Real Real.instLE v (ec91734_1105_1_291 x))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (hu : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u) (t : Nat) (h : And (@LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P t) (ec91734_1105_1_251 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_251 u x) (ec91734_1105_1_413 P (ec91734_1105_1_81 t ec91734_1105_1_53)))) ↦ @And.casesOn.{0} (@LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P t) (ec91734_1105_1_522 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_522 u x) (ec91734_1105_1_525 P t)) (fun (x_1 : And (@LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P t) (ec91734_1105_1_522 u x)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_522 u x) (ec91734_1105_1_525 P t))) ↦ @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec91734_1105_1_521 P u t)) (And (@LE.le.{0} Real Real.instLE x v) (@LE.le.{0} Real Real.instLE v (ec91734_1105_1_291 x)))) h fun (h : @LE.le.{0} Real ec91734_1105_1_205 (ec91734_1105_1_413 P t) (ec91734_1105_1_522 u x)) (h' : @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_192) (ec91734_1105_1_522 u x) (ec91734_1105_1_525 P t)) ↦ @Exists.intro.{1} Real (fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec91734_1105_1_521 P u t)) (And (@LE.le.{0} Real Real.instLE x v) (@LE.le.{0} Real Real.instLE v (ec91734_1105_1_291 x)))) (ec91734_1105_1_539 P u t) (@And.intro (@Exists.{1} Nat fun (t_1 : Nat) ↦ @Eq.{1} Real (ec91734_1105_1_539 P u t) (ec91734_1105_1_521 P u t_1)) (And (@LE.le.{0} Real Real.instLE x (ec91734_1105_1_539 P u t)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_539 P u t) (ec91734_1105_1_291 x))) (@Exists.intro.{1} Nat (fun (t_1 : Nat) ↦ @Eq.{1} Real (ec91734_1105_1_539 P u t) (ec91734_1105_1_521 P u t_1)) (ec91734_1105_1_523 t) (@rfl.{1} Real (ec91734_1105_1_539 P u t))) (@And.intro (@LE.le.{0} Real Real.instLE x (ec91734_1105_1_539 P u t)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_539 P u t) (ec91734_1105_1_291 x)) ((by have ec_h := (@LT.lt.le.{0} Real Real.instPreorder x (ec91734_1105_1_540 P u t) (@Iff.mp (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_20) (ec91734_1105_1_533 u x) (ec91734_1105_1_534 P t)) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_20) x (ec91734_1105_1_540 P u t)) (@div_lt_iff₀.{0} Real ec91734_1105_1_84 Real.partialOrder ec91734_1105_1_270 (ec91734_1105_1_534 P t) x u hu) h')); (try unfold Preorder.toLE Real.instPreorder HMul.hMul instHMul MulZeroClass.toMul MulZeroOneClass.toMulZeroClass MonoidWithZero.toMulZeroOneClass GroupWithZero.toMonoidWithZero DivisionSemiring.toGroupWithZero Semifield.toDivisionSemiring Field.toSemifield Real.instField HPow.hPow instHPow NPow.toPow Monoid.toNPow Semiring.toMonoid Real.semiring at ec_h); exact ec_h)) ((by (try delta OAI.NumberTheory.ABC.Transport.Expansion.level Nat.cast OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s); exact (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_1105_1_77 (ec91734_1105_1_532 P t) u) (ec91734_1105_1_291 x)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_77 (ec91734_1105_1_536 P t) u) (ec91734_1105_1_291 x)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec91734_1105_1_77 (ec91734_1105_1_532 P t) u) (ec91734_1105_1_291 x)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_77 (ec91734_1105_1_536 P t) u) (ec91734_1105_1_291 x))) (@ec91734_1105_1_7 (ec91734_1105_1_532 P t) (ec91734_1105_1_536 P t) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec91734_1105_1_77 _a u) (ec91734_1105_1_291 x)) (@pow_succ'.{0} Real Real.instMonoid (ec91734_1105_1_386 P) t))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_1105_1_77 (ec91734_1105_1_536 P t) u) (ec91734_1105_1_291 x)) (@LE.le.{0} Real Real.instLE (ec91734_1105_1_538 P u t) (ec91734_1105_1_291 x)) ((by (try delta MulOne.toMul MulOneClass.toMulOne Monoid.toMulOneClass); exact (@ec91734_1105_1_7 (ec91734_1105_1_141 (ec91734_1105_1_405 P (ec91734_1105_1_535 P t)) u) (ec91734_1105_1_538 P u t) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec91734_1105_1_291 x)) (@mul_assoc.{0} Real Real.instSemigroup (ec91734_1105_1_386 P) (ec91734_1105_1_535 P t) u)))) (@mul_le_mul.{0} Real ec91734_1105_1_13 Real.instZero Real.instPreorder (ec91734_1105_1_386 P) ec91734_1105_1_250 (ec91734_1105_1_537 P u t) x ec91734_1105_1_35 (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (ec91734_1105_1_516 P) (@Iff.mp (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_1105_1_20) (ec91734_1105_1_535 P t) (ec91734_1105_1_533 u x)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_1105_1_20) (ec91734_1105_1_261 (ec91734_1105_1_535 P t) u) x) (@le_div_iff₀.{0} Real ec91734_1105_1_84 Real.partialOrder ec91734_1105_1_270 (ec91734_1105_1_535 P t) x u hu) h) (@ec91734_1105_1_166 (ec91734_1105_1_537 P u t) (@mul_pos.{0} Real ec91734_1105_1_24 (ec91734_1105_1_535 P t) u ec91734_1105_1_20 ec91734_1105_1_34 (@pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder (ec91734_1105_1_386 P) ec91734_1105_1_34 (@IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@lt_add_of_lt_of_nonneg.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid) ec91734_1105_1_20 ec91734_1105_1_38 (ec91734_1105_1_342 P) ec91734_1105_1_63 ec91734_1105_1_56 ec91734_1105_1_339 (@Mathlib.Meta.Positivity.div_nonneg_of_pos_of_nonneg.{0} Real ec91734_1105_1_84 Real.partialOrder ec91734_1105_1_56 (ec91734_1105_1_306 P) ec91734_1105_1_272 ec91734_1105_1_339 (@mul_nonneg.{0} Real ec91734_1105_1_24 ec91734_1105_1_249 (ec91734_1105_1_37 P) ec91734_1105_1_20 ec91734_1105_1_35 (@ec91734_1105_1_166 ec91734_1105_1_249 (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec91734_1105_1_249 (nat_lit 8) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec91734_1105_1_71 ec91734_1105_1_249 (nat_lit 8) (@Eq.refl.{1} Real (ec91734_1105_1_8 (ec91734_1105_1_23 ec91734_1105_1_73 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 6)))))) (@Eq.refl.{1} Bool (ec91734_1105_1_62 (nat_lit 8))))) (@Nat.cast_nonneg'.{0} Real ec91734_1105_1_45 Real.partialOrder ec91734_1105_1_38 Real.instZeroLEOneClass (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))))) t) hu)) (@Mathlib.Meta.NormNum.isNat_le_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing ec91734_1105_1_63 ec91734_1105_1_250 (nat_lit 0) (nat_lit 2) (@ec91734_1105_1_71 ec91734_1105_1_63 (nat_lit 0) (@Nat.cast_zero.{0} Real ec91734_1105_1_45)) (@ec91734_1105_1_71 ec91734_1105_1_250 (nat_lit 2) (@Eq.refl.{1} Real (ec91734_1105_1_1 (ec91734_1105_1_3 ec91734_1105_1_73 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))))) (@Eq.refl.{1} Bool Bool.true)))))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Reach a target on the geometric grid. -/
theorem cross {u x : ℝ} (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = level P.s u t) ∧ x ≤ v ∧ v ≤ 2 * x := by
  -- Use the geometric grid from the ABC network construction.
  exact (ec91734_1105_1_520 P u x hu hx (ec91734_1105_1_541 P u x hu))

namespace Range

variable {P}
  {u : ℝ}

theorem ec91734_2524_1_30 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91734_2524_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_81

theorem ec91734_2524_1_96 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_53 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LT.lt.{0} Real Real.instLT (ec91734_2524_1_53 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_53 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91734_2524_1_53 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_53 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE (ec91734_2524_1_53 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_53 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91734_2524_1_53 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_53 P) → @LE.le.{0} Real Real.instLE (ec91734_2524_1_53 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2524_1_53 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2524_1_53 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2524_1_53 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false u (ec91734_2524_1_53 P)

@[reducible] noncomputable def ec91734_2524_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_81

theorem ec91734_2524_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_2524_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec91734_2524_1_81

theorem ec91734_2524_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_2524_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec91734_2524_1_81

theorem ec91734_2524_1_133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_2524_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec91734_2524_1_81

theorem ec91734_2524_1_134 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_2524_1_81) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec91734_2524_1_81 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec91734_2524_1_81

@[reducible] noncomputable def ec91734_2524_1_141 :
    Nat :=
  ec91734_2524_1_92 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_142 :
    Nat :=
  ec91734_2524_1_97 (nat_lit 1)

theorem ec91734_2524_1_144 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_2524_1_81), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 s ec91734_2524_1_81 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec91734_2524_1_81

@[reducible] noncomputable def ec91734_2524_1_184 :
    Nat :=
  ec91734_2524_1_97 ec91734_2524_1_18

@[reducible] noncomputable def ec91734_2524_1_186 :
    Nat :=
  Nat.mul (nat_lit 3519) ec91734_2524_1_142

@[reducible] noncomputable def ec91734_2524_1_190 :
    Nat :=
  Nat.mul (nat_lit 3519) ec91734_2524_1_141

@[reducible] noncomputable def ec91734_2524_1_200 :
    Nat :=
  ec91734_2524_1_92 ec91734_2524_1_18

@[reducible] noncomputable def ec91734_2524_1_209 :
    Nat → Nat :=
  Nat.add ec91734_2524_1_190

@[reducible] noncomputable def ec91734_2524_1_223 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2524_1_184

@[reducible] noncomputable def ec91734_2524_1_225 :
    Nat :=
  ec91734_2524_1_97 ec91734_2524_1_36

@[reducible] noncomputable def ec91734_2524_1_244 :
    Nat :=
  ec91734_2524_1_92 ec91734_2524_1_36

@[reducible] noncomputable def ec91734_2524_1_246 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2524_1_200

@[reducible] noncomputable def ec91734_2524_1_257 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2524_1_225

@[reducible] noncomputable def ec91734_2524_1_314 :
    Nat :=
  ec91734_2524_1_209 ec91734_2524_1_223

@[reducible] noncomputable def ec91734_2524_1_318 :
    Nat :=
  Nat.add ec91734_2524_1_244 ec91734_2524_1_184

@[reducible] noncomputable def ec91734_2524_1_323 :
    Nat :=
  Nat.add ec91734_2524_1_200 ec91734_2524_1_225

@[reducible] noncomputable def ec91734_2524_1_327 :
    Nat :=
  ec91734_2524_1_209 ec91734_2524_1_257

@[reducible] noncomputable def ec91734_2524_1_339 :
    Nat :=
  ec91734_2524_1_21 ec91734_2524_1_318

@[reducible] noncomputable def ec91734_2524_1_346 :
    Nat :=
  ec91734_2524_1_21 ec91734_2524_1_323

@[reducible] noncomputable def ec91734_2524_1_467 :
    Nat :=
  Nat.add ec91734_2524_1_327 ec91734_2524_1_339

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


