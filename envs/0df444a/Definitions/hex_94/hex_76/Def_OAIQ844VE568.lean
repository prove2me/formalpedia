-- Prove2me | Definitions.hex_94.hex_76.Def_OAIQ844VE568
-- name    : OAIQ844VE568
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:37:54.72729+00:00
-- url     : https://prove2.me/theorems/94764e2c-696d-5ef9-8ea9-8da3578166bf
-- title:
--   Definitions bundle OAIQ844VE568 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 879 declarations of OpenAI's Lean: 878 definitions and 1 inductive type or structure. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_1`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_11`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_15`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_16`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_17`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_18`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_19`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_2`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_25`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_26`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_3`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_32`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_34`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_35`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_362`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_38`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_4`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_40`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_42` and 839 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE563` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE576`, `OAIQ844VE578`, `OAIQ844VE579`, `OAIQ844VE580`, `OAIQ844VE581`, `OAIQ844VE582` and `OAIQ844VE583`.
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
import Definitions.hex_b4.hex_c8.Def_OAIQ844VE563

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

attribute [local instance] s_ne_zero

variable {P : ProbeParameters}

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_518

@[reducible] noncomputable def ec86419_2359_1_558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_540

@[reducible] noncomputable def ec86419_2359_1_754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_744

@[reducible] noncomputable def ec86419_2359_1_1391 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_540) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_540 (ec86419_2359_1_632 P) (ec86419_2359_1_1385 P v)

@[reducible] noncomputable def ec86419_2359_1_1395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)

@[reducible] noncomputable def ec86419_2359_1_1403 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6837164) ec86419_2359_1_754 (ec86419_2359_1_1390 P)

@[reducible] noncomputable def ec86419_2359_1_1804 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_100 P v

@[reducible] noncomputable def ec86419_2359_1_1805 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_12 P v

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

-- The initial scale uses a factor of 1000.
def start := 1000 * P.σ.S ^ 196

structure Plan where
  hub : ℝ
  pad : ℝ
  hub_grid : ∃ j, hub = Expansion.level P.s (start P) j
  pad_grid : ∃ j, pad = Expansion.level P.s hub j
  hub_lo : P.σ.S ^ 214 ≤ hub
  hub_hi : hub ≤ 2 * P.σ.S ^ 214
  pad_lo : span P 300 ≤ pad
  pad_hi : pad ≤ 2 * span P 300

@[reducible] noncomputable def ec53021_1634_1_0 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_1634_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_28 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec53021_1634_1_29 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_1634_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_1634_1_3

@[reducible] noncomputable def ec53021_1634_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_1

@[reducible] noncomputable def ec53021_1634_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec53021_1634_1_2 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_1634_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec53021_1634_1_2

@[reducible] noncomputable def ec53021_1634_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec53021_1634_1_14

@[reducible] noncomputable def ec53021_1634_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_0 P)

@[reducible] noncomputable def ec53021_1634_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_1634_1_2

@[reducible] noncomputable def ec53021_1634_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_1634_1_0 P)

@[reducible] noncomputable def ec53021_1634_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_10 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec53021_1634_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_7

@[reducible] noncomputable def ec53021_1634_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Transport.Expansion.level (ec53021_1634_1_46 P)

@[reducible] noncomputable def ec53021_1634_1_60 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_46 P)

@[reducible] noncomputable def ec53021_1634_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_37

@[reducible] noncomputable def ec53021_1634_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_47

@[reducible] noncomputable def ec53021_1634_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec53021_1634_1_44 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_1634_1_44

@[reducible] noncomputable def ec53021_1634_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) (nat_lit 1) ec53021_1634_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 123692951913963068))

@[reducible] noncomputable def ec53021_1634_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_65

@[reducible] noncomputable def ec53021_1634_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_61

@[reducible] noncomputable def ec53021_1634_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_91

@[reducible] noncomputable def ec53021_1634_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec53021_1634_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1851792))

@[reducible] noncomputable def ec53021_1634_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_85

@[reducible] noncomputable def ec53021_1634_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec53021_1634_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_95

@[reducible] noncomputable def ec53021_1634_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_99

@[reducible] noncomputable def ec53021_1634_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_106

@[reducible] noncomputable def ec53021_1634_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_107

@[reducible] noncomputable def ec53021_1634_1_114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_104 (ec53021_1634_1_0 P)

@[reducible] noncomputable def ec53021_1634_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_113

@[reducible] noncomputable def ec53021_1634_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_112

@[reducible] noncomputable def ec53021_1634_1_122 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec53021_1634_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_115

@[reducible] noncomputable def ec53021_1634_1_125 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_1634_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_38 (ec53021_1634_1_0 P) ec53021_1634_1_101

@[reducible] noncomputable def ec53021_1634_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_116

@[reducible] noncomputable def ec53021_1634_1_129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_114 P ec53021_1634_1_36

@[reducible] noncomputable def ec53021_1634_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_114 P ec53021_1634_1_31

@[reducible] noncomputable def ec53021_1634_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_7 ec53021_1634_1_48 ec53021_1634_1_84

@[reducible] noncomputable def ec53021_1634_1_132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_114 P ec53021_1634_1_34

@[reducible] noncomputable def ec53021_1634_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_124

@[reducible] noncomputable def ec53021_1634_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_127

@[reducible] noncomputable def ec53021_1634_1_137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec53021_1634_1_126

@[reducible] noncomputable def ec53021_1634_1_138 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_130 P)

@[reducible] noncomputable def ec53021_1634_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_1634_1_129 P)

@[reducible] noncomputable def ec53021_1634_1_142 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_129 P)

@[reducible] noncomputable def ec53021_1634_1_143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_1634_1_132 P)

@[reducible] noncomputable def ec53021_1634_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_1634_1_132 P)

@[reducible] noncomputable def ec53021_1634_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_133

@[reducible] noncomputable def ec53021_1634_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_135

@[reducible] noncomputable def ec53021_1634_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_145

@[reducible] noncomputable def ec53021_1634_1_150 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec53021_1634_1_129 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec53021_1634_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_146

@[reducible] noncomputable def ec53021_1634_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_70 (ec53021_1634_1_125 P)

@[reducible] noncomputable def ec53021_1634_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_152

@[reducible] noncomputable def ec53021_1634_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_149

@[reducible] noncomputable def ec53021_1634_1_165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_62 ec53021_1634_1_120 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec53021_1634_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_161

@[reducible] noncomputable def ec53021_1634_1_172 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec53021_1634_1_165 P)

@[reducible] noncomputable def ec53021_1634_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53021_1634_1_16 (ec53021_1634_1_150 P)

@[reducible] noncomputable def ec53021_1634_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_169

@[reducible] noncomputable def ec53021_1634_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_47 ec53021_1634_1_20 ec53021_1634_1_131

@[reducible] noncomputable def ec53021_1634_1_181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_172 P)

@[reducible] noncomputable def ec53021_1634_1_182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_62 ec53021_1634_1_141 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec53021_1634_1_184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec53021_1634_1_182 P)

@[reducible] noncomputable def ec53021_1634_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_177

@[reducible] noncomputable def ec53021_1634_1_190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_184 P)

@[reducible] noncomputable def ec53021_1634_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_188

@[reducible] noncomputable def ec53021_1634_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_191

@[reducible] noncomputable def ec53021_1634_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_1 ec53021_1634_1_134 ec53021_1634_1_97

@[reducible] noncomputable def ec53021_1634_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_196

@[reducible] noncomputable def ec53021_1634_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_1634_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec53021_1634_1_3 ec53021_1634_1_151 ec53021_1634_1_96

@[reducible] noncomputable def ec53021_1634_1_209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_62 (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_1634_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_205

@[reducible] noncomputable def ec53021_1634_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_210

@[reducible] noncomputable def ec53021_1634_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_209 P)

@[reducible] noncomputable def ec53021_1634_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_155 (ec53021_1634_1_129 P)

@[reducible] noncomputable def ec53021_1634_1_223 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_62 ec53021_1634_1_122 (ec53021_1634_1_132 P)

@[reducible] noncomputable def ec53021_1634_1_226 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_155 (ec53021_1634_1_137 P)

@[reducible] noncomputable def ec53021_1634_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206

@[reducible] noncomputable def ec53021_1634_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_222 P)

@[reducible] noncomputable def ec53021_1634_1_233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_1634_1_223 P)

@[reducible] noncomputable def ec53021_1634_1_248 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec53021_1634_1_223 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec53021_1634_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_1634_1_2) :=
  ec53021_1634_1_38 ec53021_1634_1_194 ec53021_1634_1_101

@[reducible] noncomputable def ec53021_1634_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53021_1634_1_70 ec53021_1634_1_251

@[reducible] noncomputable def ec53021_1634_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_65 ec53021_1634_1_136 ec53021_1634_1_178

@[reducible] noncomputable def ec53021_1634_1_287 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_37 (ec53021_1634_1_139 P) ec53021_1634_1_198

@[reducible] noncomputable def ec53021_1634_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_85 ec53021_1634_1_30 ec53021_1634_1_278

@[reducible] noncomputable def ec53021_1634_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec53021_1634_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec53021_1634_1_14 (ec53021_1634_1_132 P) (ec53021_1634_1_248 P)

@[reducible] noncomputable def ec53021_1634_1_315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_61 (ec53021_1634_1_45 P) (ec53021_1634_1_287 P)

@[reducible] noncomputable def ec53021_1634_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)

@[reducible] noncomputable def ec53021_1634_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_99) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_99 ec53021_1634_1_25 ec53021_1634_1_305

@[reducible] noncomputable def ec53021_1634_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_91 (ec53021_1634_1_143 P) (ec53021_1634_1_315 P)

@[reducible] noncomputable def ec53021_1634_1_362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_107 (ec53021_1634_1_130 P) ec53021_1634_1_335

@[reducible] noncomputable def ec53021_1634_1_380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_113 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_1634_1_362 P)

@[reducible] noncomputable def ec53021_1634_1_394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_95 ec53021_1634_1_202 (ec53021_1634_1_351 P)

@[reducible] noncomputable def ec53021_1634_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_115 (ec53021_1634_1_138 P) (ec53021_1634_1_380 P)

@[reducible] noncomputable def ec53021_1634_1_407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_124 (ec53021_1634_1_40 P) (ec53021_1634_1_401 P)

@[reducible] noncomputable def ec53021_1634_1_411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_106 (ec53021_1634_1_233 P) (ec53021_1634_1_394 P)

@[reducible] noncomputable def ec53021_1634_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_112 ec53021_1634_1_26 (ec53021_1634_1_411 P)

@[reducible] noncomputable def ec53021_1634_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_133 (ec53021_1634_1_181 P) (ec53021_1634_1_407 P)

@[reducible] noncomputable def ec53021_1634_1_422 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_116 ec53021_1634_1_23 (ec53021_1634_1_416 P)

@[reducible] noncomputable def ec53021_1634_1_424 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_127 ec53021_1634_1_22 (ec53021_1634_1_422 P)

@[reducible] noncomputable def ec53021_1634_1_425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_145 (ec53021_1634_1_165 P) (ec53021_1634_1_419 P)

@[reducible] noncomputable def ec53021_1634_1_427 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_135 ec53021_1634_1_21 (ec53021_1634_1_424 P)

@[reducible] noncomputable def ec53021_1634_1_429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_146 ec53021_1634_1_18 (ec53021_1634_1_427 P)

@[reducible] noncomputable def ec53021_1634_1_431 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_149 (ec53021_1634_1_142 P) (ec53021_1634_1_425 P)

@[reducible] noncomputable def ec53021_1634_1_434 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) ec53021_1634_1_152) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) ec53021_1634_1_152 ec53021_1634_1_19 (ec53021_1634_1_429 P)

@[reducible] noncomputable def ec53021_1634_1_441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)

@[reducible] noncomputable def ec53021_1634_1_455 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_161 (ec53021_1634_1_213 P) (ec53021_1634_1_431 P)

@[reducible] noncomputable def ec53021_1634_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_169) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_169 (ec53021_1634_1_190 P) (ec53021_1634_1_455 P)

@[reducible] noncomputable def ec53021_1634_1_459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_177 (ec53021_1634_1_29 P) (ec53021_1634_1_458 P)

@[reducible] noncomputable def ec53021_1634_1_463 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_188 (ec53021_1634_1_182 P) (ec53021_1634_1_459 P)

@[reducible] noncomputable def ec53021_1634_1_465 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_191) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_191 ec53021_1634_1_160 (ec53021_1634_1_463 P)

@[reducible] noncomputable def ec53021_1634_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_196 (ec53021_1634_1_60 P) (ec53021_1634_1_465 P)

@[reducible] noncomputable def ec53021_1634_1_548 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_205 (ec53021_1634_1_547 hub) (ec53021_1634_1_466 P)

@[reducible] noncomputable def ec53021_1634_1_549 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_210) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) ec53021_1634_1_210 (ec53021_1634_1_231 P) (ec53021_1634_1_548 P hub)

@[reducible] noncomputable def ec53021_1634_1_553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)

@[reducible] noncomputable def ec53021_1634_1_600 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_553 P hub

@[reducible] noncomputable def ec53021_1634_1_624 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_548 P hub

@[reducible] noncomputable def ec53021_1634_1_628 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_600 P hub

@[reducible] noncomputable def ec53021_1634_1_649 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) ec53021_1634_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_624 P hub

-- Leakage bound on an ordinary expansion beginning at u.
def leakage (u : ℝ) := exp (-u / (64 * P.s))

@[reducible] noncomputable def ec53021_2221_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_2221_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_7

@[reducible] noncomputable def ec53021_2221_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_4 P)

@[reducible] noncomputable def ec53021_2221_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec53021_2221_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec53021_2221_1_2

@[reducible] noncomputable def ec53021_2221_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_5

@[reducible] noncomputable def ec53021_2221_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2221_1_6

@[reducible] noncomputable def ec53021_2221_1_33 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_19 P)

@[reducible] noncomputable def ec53021_2221_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_17

@[reducible] noncomputable def ec53021_2221_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_2221_1_18 P)

@[reducible] noncomputable def ec53021_2221_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_22

@[reducible] noncomputable def ec53021_2221_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_35

@[reducible] noncomputable def ec53021_2221_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_38

@[reducible] noncomputable def ec53021_2221_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) (ec53021_2221_1_19 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260))

@[reducible] noncomputable def ec53021_2221_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec53021_2221_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_51

@[reducible] noncomputable def ec53021_2221_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 91228))

@[reducible] noncomputable def ec53021_2221_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_54

@[reducible] noncomputable def ec53021_2221_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31588559104348))

@[reducible] noncomputable def ec53021_2221_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_33 P) ec53021_2221_1_16

@[reducible] noncomputable def ec53021_2221_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_57

@[reducible] noncomputable def ec53021_2221_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_59

@[reducible] noncomputable def ec53021_2221_1_70 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P)

@[reducible] noncomputable def ec53021_2221_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_65

@[reducible] noncomputable def ec53021_2221_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_64

@[reducible] noncomputable def ec53021_2221_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_71

@[reducible] noncomputable def ec53021_2221_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_72

@[reducible] noncomputable def ec53021_2221_1_75 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 64) (@instOfNatAtLeastTwo.{0} Real (nat_lit 64) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 63) (instOfNatNat (nat_lit 63))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 62) (instOfNatNat (nat_lit 62))))))

@[reducible] noncomputable def ec53021_2221_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_74

@[reducible] noncomputable def ec53021_2221_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_73

@[reducible] noncomputable def ec53021_2221_1_79 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec53021_2221_1_81 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_70 P ec53021_2221_1_24

@[reducible] noncomputable def ec53021_2221_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_70 P ec53021_2221_1_21

@[reducible] noncomputable def ec53021_2221_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_70 P ec53021_2221_1_23

@[reducible] noncomputable def ec53021_2221_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_77

@[reducible] noncomputable def ec53021_2221_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_78

@[reducible] noncomputable def ec53021_2221_1_89 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_83 P)

@[reducible] noncomputable def ec53021_2221_1_92 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_81 P)

@[reducible] noncomputable def ec53021_2221_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_82 P)

@[reducible] noncomputable def ec53021_2221_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_84

@[reducible] noncomputable def ec53021_2221_1_95 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_0 (ec53021_2221_1_81 P)

@[reducible] noncomputable def ec53021_2221_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_87

@[reducible] noncomputable def ec53021_2221_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_94

@[reducible] noncomputable def ec53021_2221_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_95 P)

@[reducible] noncomputable def ec53021_2221_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_98

@[reducible] noncomputable def ec53021_2221_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_102

@[reducible] noncomputable def ec53021_2221_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_37 (ec53021_2221_1_82 P)

@[reducible] noncomputable def ec53021_2221_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_100

@[reducible] noncomputable def ec53021_2221_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_106

@[reducible] noncomputable def ec53021_2221_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_104

@[reducible] noncomputable def ec53021_2221_1_114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_37 ec53021_2221_1_75 (ec53021_2221_1_19 P)

@[reducible] noncomputable def ec53021_2221_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_110

@[reducible] noncomputable def ec53021_2221_1_119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_105 P ec53021_2221_1_30

@[reducible] noncomputable def ec53021_2221_1_120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_114 P)

@[reducible] noncomputable def ec53021_2221_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_115

@[reducible] noncomputable def ec53021_2221_1_129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_0 (ec53021_2221_1_114 P)

@[reducible] noncomputable def ec53021_2221_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_120 P)

@[reducible] noncomputable def ec53021_2221_1_131 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_47 ec53021_2221_1_30 (ec53021_2221_1_81 P)

@[reducible] noncomputable def ec53021_2221_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_124

@[reducible] noncomputable def ec53021_2221_1_138 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_129 P)

@[reducible] noncomputable def ec53021_2221_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_37 ec53021_2221_1_30 (ec53021_2221_1_95 P)

@[reducible] noncomputable def ec53021_2221_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_134

@[reducible] noncomputable def ec53021_2221_1_143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_5 (ec53021_2221_1_89 P) ec53021_2221_1_60

@[reducible] noncomputable def ec53021_2221_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_11 (ec53021_2221_1_131 P)

@[reducible] noncomputable def ec53021_2221_1_145 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_7 (ec53021_2221_1_89 P) ec53021_2221_1_58

@[reducible] noncomputable def ec53021_2221_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_140

@[reducible] noncomputable def ec53021_2221_1_152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_37 (ec53021_2221_1_129 P)

@[reducible] noncomputable def ec53021_2221_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2221_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec53021_2221_1_6 ec53021_2221_1_103 ec53021_2221_1_56

@[reducible] noncomputable def ec53021_2221_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_147

@[reducible] noncomputable def ec53021_2221_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_156

@[reducible] noncomputable def ec53021_2221_1_162 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_37 (ec53021_2221_1_144 P)

@[reducible] noncomputable def ec53021_2221_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_158

@[reducible] noncomputable def ec53021_2221_1_166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec53021_2221_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec53021_2221_1_2 (ec53021_2221_1_114 P) (ec53021_2221_1_55 P)

@[reducible] noncomputable def ec53021_2221_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_37 ec53021_2221_1_79 (ec53021_2221_1_83 P)

@[reducible] noncomputable def ec53021_2221_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_152 P ec53021_2221_1_30

@[reducible] noncomputable def ec53021_2221_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153

@[reducible] noncomputable def ec53021_2221_1_181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_11 (ec53021_2221_1_167 P)

@[reducible] noncomputable def ec53021_2221_1_187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_105 P (ec53021_2221_1_95 P)

@[reducible] noncomputable def ec53021_2221_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_162 P ec53021_2221_1_30

@[reducible] noncomputable def ec53021_2221_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_187 P)

@[reducible] noncomputable def ec53021_2221_1_196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_22 (ec53021_2221_1_33 P) (ec53021_2221_1_143 P)

@[reducible] noncomputable def ec53021_2221_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_17 (ec53021_2221_1_33 P) (ec53021_2221_1_145 P)

@[reducible] noncomputable def ec53021_2221_1_199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)

@[reducible] noncomputable def ec53021_2221_1_217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_37 (ec53021_2221_1_181 P)

@[reducible] noncomputable def ec53021_2221_1_228 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2221_1_138 P) (ec53021_2221_1_89 P)

@[reducible] noncomputable def ec53021_2221_1_230 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_152 P (ec53021_2221_1_83 P)

@[reducible] noncomputable def ec53021_2221_1_234 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_217 P ec53021_2221_1_30

@[reducible] noncomputable def ec53021_2221_1_235 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_2221_1_230 P)

@[reducible] noncomputable def ec53021_2221_1_236 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_105 P (ec53021_2221_1_139 P)

@[reducible] noncomputable def ec53021_2221_1_240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_230 P)

@[reducible] noncomputable def ec53021_2221_1_241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_236 P)

@[reducible] noncomputable def ec53021_2221_1_243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_162 P (ec53021_2221_1_82 P)

@[reducible] noncomputable def ec53021_2221_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec53021_2221_1_243 P)

@[reducible] noncomputable def ec53021_2221_1_250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_246 P)

@[reducible] noncomputable def ec53021_2221_1_264 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_162 P (ec53021_2221_1_119 P)

@[reducible] noncomputable def ec53021_2221_1_271 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_35 ec53021_2221_1_88 (ec53021_2221_1_197 P)

@[reducible] noncomputable def ec53021_2221_1_272 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_38 ec53021_2221_1_88 (ec53021_2221_1_196 P)

@[reducible] noncomputable def ec53021_2221_1_284 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_152 P (ec53021_2221_1_167 P)

@[reducible] noncomputable def ec53021_2221_1_286 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_284 P)

@[reducible] noncomputable def ec53021_2221_1_288 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_47 (ec53021_2221_1_181 P) (ec53021_2221_1_114 P)

@[reducible] noncomputable def ec53021_2221_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_217 P (ec53021_2221_1_129 P)

@[reducible] noncomputable def ec53021_2221_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec53021_2221_1_288 P)

@[reducible] noncomputable def ec53021_2221_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_295 P)

@[reducible] noncomputable def ec53021_2221_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_51 ec53021_2221_1_16 (ec53021_2221_1_271 P)

@[reducible] noncomputable def ec53021_2221_1_301 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_54 ec53021_2221_1_16 (ec53021_2221_1_272 P)

@[reducible] noncomputable def ec53021_2221_1_305 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_217 P (ec53021_2221_1_174 P)

@[reducible] noncomputable def ec53021_2221_1_316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_59 ec53021_2221_1_13 (ec53021_2221_1_301 P)

@[reducible] noncomputable def ec53021_2221_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_57 (ec53021_2221_1_92 P) (ec53021_2221_1_300 P)

@[reducible] noncomputable def ec53021_2221_1_332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_65 ec53021_2221_1_15 (ec53021_2221_1_316 P)

@[reducible] noncomputable def ec53021_2221_1_358 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_64 ec53021_2221_1_13 (ec53021_2221_1_331 P)

@[reducible] noncomputable def ec53021_2221_1_375 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_71 (ec53021_2221_1_250 P) (ec53021_2221_1_332 P)

@[reducible] noncomputable def ec53021_2221_1_377 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_72 (ec53021_2221_1_194 P) (ec53021_2221_1_358 P)

@[reducible] noncomputable def ec53021_2221_1_389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_73 (ec53021_2221_1_236 P) (ec53021_2221_1_375 P)

@[reducible] noncomputable def ec53021_2221_1_390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_74 (ec53021_2221_1_240 P) (ec53021_2221_1_377 P)

@[reducible] noncomputable def ec53021_2221_1_391 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_77 (ec53021_2221_1_93 P) (ec53021_2221_1_390 P)

@[reducible] noncomputable def ec53021_2221_1_393 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_78 (ec53021_2221_1_243 P) (ec53021_2221_1_389 P)

@[reducible] noncomputable def ec53021_2221_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_84 (ec53021_2221_1_138 P) (ec53021_2221_1_391 P)

@[reducible] noncomputable def ec53021_2221_1_400 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_94 (ec53021_2221_1_18 P) (ec53021_2221_1_396 P)

@[reducible] noncomputable def ec53021_2221_1_402 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_100 (ec53021_2221_1_120 P) (ec53021_2221_1_400 P)

@[reducible] noncomputable def ec53021_2221_1_403 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_87 (ec53021_2221_1_284 P) (ec53021_2221_1_393 P)

@[reducible] noncomputable def ec53021_2221_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) ec53021_2221_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) ec53021_2221_1_106 (ec53021_2221_1_101 P) (ec53021_2221_1_402 P)

@[reducible] noncomputable def ec53021_2221_1_411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)

@[reducible] noncomputable def ec53021_2221_1_424 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_98 (ec53021_2221_1_297 P) (ec53021_2221_1_403 P)

@[reducible] noncomputable def ec53021_2221_1_428 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_102 (ec53021_2221_1_187 P) (ec53021_2221_1_424 P)

@[reducible] noncomputable def ec53021_2221_1_430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_104 (ec53021_2221_1_294 P) (ec53021_2221_1_428 P)

@[reducible] noncomputable def ec53021_2221_1_433 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_110 (ec53021_2221_1_230 P) (ec53021_2221_1_430 P)

@[reducible] noncomputable def ec53021_2221_1_434 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_115 (ec53021_2221_1_240 P) (ec53021_2221_1_433 P)

@[reducible] noncomputable def ec53021_2221_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_124 ec53021_2221_1_107 (ec53021_2221_1_434 P)

@[reducible] noncomputable def ec53021_2221_1_437 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_134 (ec53021_2221_1_138 P) (ec53021_2221_1_436 P)

@[reducible] noncomputable def ec53021_2221_1_438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_140 ec53021_2221_1_14 (ec53021_2221_1_437 P)

@[reducible] noncomputable def ec53021_2221_1_439 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_147 ec53021_2221_1_12 (ec53021_2221_1_438 P)

@[reducible] noncomputable def ec53021_2221_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_156 (ec53021_2221_1_18 P) (ec53021_2221_1_439 P)

@[reducible] noncomputable def ec53021_2221_1_442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) ec53021_2221_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) ec53021_2221_1_158 (ec53021_2221_1_120 P) (ec53021_2221_1_440 P)

@[reducible] noncomputable def ec53021_2221_1_449 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)

@[reducible] noncomputable def ec53021_2381_1_0 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_2381_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_7 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec53021_2381_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec53021_2381_1_10

@[reducible] noncomputable def ec53021_2381_1_23 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_0 P)

@[reducible] noncomputable def ec53021_2381_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_6

@[reducible] noncomputable def ec53021_2381_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_2381_1_3

@[reducible] noncomputable def ec53021_2381_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_2

@[reducible] noncomputable def ec53021_2381_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2381_1_5

@[reducible] noncomputable def ec53021_2381_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_2381_1_23 P)

@[reducible] noncomputable def ec53021_2381_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_18 P)

@[reducible] noncomputable def ec53021_2381_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_24

@[reducible] noncomputable def ec53021_2381_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_28

@[reducible] noncomputable def ec53021_2381_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_52

@[reducible] noncomputable def ec53021_2381_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_53

@[reducible] noncomputable def ec53021_2381_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec53021_2381_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17814448))

@[reducible] noncomputable def ec53021_2381_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec53021_2381_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_64

@[reducible] noncomputable def ec53021_2381_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_65

@[reducible] noncomputable def ec53021_2381_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_73

@[reducible] noncomputable def ec53021_2381_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_70

@[reducible] noncomputable def ec53021_2381_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_81

@[reducible] noncomputable def ec53021_2381_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_82

@[reducible] noncomputable def ec53021_2381_1_89 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_77 (ec53021_2381_1_0 P)

@[reducible] noncomputable def ec53021_2381_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_87

@[reducible] noncomputable def ec53021_2381_1_92 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_77 (ec53021_2381_1_18 P)

@[reducible] noncomputable def ec53021_2381_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_88

@[reducible] noncomputable def ec53021_2381_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_93

@[reducible] noncomputable def ec53021_2381_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_91

@[reducible] noncomputable def ec53021_2381_1_100 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec53021_2381_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_89 P ec53021_2381_1_27

@[reducible] noncomputable def ec53021_2381_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_89 P ec53021_2381_1_22

@[reducible] noncomputable def ec53021_2381_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_95

@[reducible] noncomputable def ec53021_2381_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_99

@[reducible] noncomputable def ec53021_2381_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_92 P ec53021_2381_1_29

@[reducible] noncomputable def ec53021_2381_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_103 P)

@[reducible] noncomputable def ec53021_2381_1_110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_92 P ec53021_2381_1_19

@[reducible] noncomputable def ec53021_2381_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_102 P)

@[reducible] noncomputable def ec53021_2381_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_106

@[reducible] noncomputable def ec53021_2381_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_105

@[reducible] noncomputable def ec53021_2381_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_107 P)

@[reducible] noncomputable def ec53021_2381_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_110 P)

@[reducible] noncomputable def ec53021_2381_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_114

@[reducible] noncomputable def ec53021_2381_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_112

@[reducible] noncomputable def ec53021_2381_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_119

@[reducible] noncomputable def ec53021_2381_1_121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_109 P) ec53021_2381_1_12

@[reducible] noncomputable def ec53021_2381_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_117

@[reducible] noncomputable def ec53021_2381_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_120

@[reducible] noncomputable def ec53021_2381_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_122

@[reducible] noncomputable def ec53021_2381_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_124

@[reducible] noncomputable def ec53021_2381_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_128

@[reducible] noncomputable def ec53021_2381_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_132

@[reducible] noncomputable def ec53021_2381_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_2 ec53021_2381_1_104 ec53021_2381_1_67

@[reducible] noncomputable def ec53021_2381_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_136

@[reducible] noncomputable def ec53021_2381_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2381_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec53021_2381_1_5 ec53021_2381_1_118 ec53021_2381_1_68

@[reducible] noncomputable def ec53021_2381_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) (nat_lit 1) ec53021_2381_1_147 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284144))

@[reducible] noncomputable def ec53021_2381_1_172 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_44 ec53021_2381_1_100 (ec53021_2381_1_103 P)

@[reducible] noncomputable def ec53021_2381_1_180 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_44 ec53021_2381_1_97 (ec53021_2381_1_107 P)

@[reducible] noncomputable def ec53021_2381_1_181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_172 P)

@[reducible] noncomputable def ec53021_2381_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157

@[reducible] noncomputable def ec53021_2381_1_188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_180 P)

@[reducible] noncomputable def ec53021_2381_1_191 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec53021_2381_1_172 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec53021_2381_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_2381_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec53021_2381_1_3 ec53021_2381_1_140 ec53021_2381_1_66

@[reducible] noncomputable def ec53021_2381_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_6 ec53021_2381_1_32 ec53021_2381_1_163

@[reducible] noncomputable def ec53021_2381_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_44 (ec53021_2381_1_180 P)

@[reducible] noncomputable def ec53021_2381_1_215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194

@[reducible] noncomputable def ec53021_2381_1_232 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_28 (ec53021_2381_1_116 P) ec53021_2381_1_143

@[reducible] noncomputable def ec53021_2381_1_248 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec53021_2381_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec53021_2381_1_10 (ec53021_2381_1_103 P) (ec53021_2381_1_191 P)

@[reducible] noncomputable def ec53021_2381_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_24 ec53021_2381_1_104 ec53021_2381_1_203

@[reducible] noncomputable def ec53021_2381_1_256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P)

@[reducible] noncomputable def ec53021_2381_1_259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_53 (ec53021_2381_1_49 P) (ec53021_2381_1_232 P)

@[reducible] noncomputable def ec53021_2381_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_52 ec53021_2381_1_17 ec53021_2381_1_253

@[reducible] noncomputable def ec53021_2381_1_278 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_204 P (ec53021_2381_1_172 P)

@[reducible] noncomputable def ec53021_2381_1_281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_278 P)

@[reducible] noncomputable def ec53021_2381_1_287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_64 ec53021_2381_1_13 ec53021_2381_1_276

@[reducible] noncomputable def ec53021_2381_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_65 (ec53021_2381_1_109 P) (ec53021_2381_1_259 P)

@[reducible] noncomputable def ec53021_2381_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_73 (ec53021_2381_1_23 P) (ec53021_2381_1_295 P)

@[reducible] noncomputable def ec53021_2381_1_316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_70 (ec53021_2381_1_111 P) ec53021_2381_1_287

@[reducible] noncomputable def ec53021_2381_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_82 (ec53021_2381_1_23 P) (ec53021_2381_1_316 P)

@[reducible] noncomputable def ec53021_2381_1_335 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_81 ec53021_2381_1_147 (ec53021_2381_1_310 P)

@[reducible] noncomputable def ec53021_2381_1_346 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_87 (ec53021_2381_1_181 P) (ec53021_2381_1_335 P)

@[reducible] noncomputable def ec53021_2381_1_350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_91 ec53021_2381_1_17 (ec53021_2381_1_346 P)

@[reducible] noncomputable def ec53021_2381_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_88 (ec53021_2381_1_281 P) (ec53021_2381_1_325 P)

@[reducible] noncomputable def ec53021_2381_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_99 ec53021_2381_1_12 (ec53021_2381_1_350 P)

@[reducible] noncomputable def ec53021_2381_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_106 ec53021_2381_1_14 (ec53021_2381_1_353 P)

@[reducible] noncomputable def ec53021_2381_1_356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_93 (ec53021_2381_1_188 P) (ec53021_2381_1_351 P)

@[reducible] noncomputable def ec53021_2381_1_357 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_112 ec53021_2381_1_13 (ec53021_2381_1_354 P)

@[reducible] noncomputable def ec53021_2381_1_361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_119 ec53021_2381_1_16 (ec53021_2381_1_357 P)

@[reducible] noncomputable def ec53021_2381_1_364 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) ec53021_2381_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) ec53021_2381_1_120 ec53021_2381_1_11 (ec53021_2381_1_361 P)

@[reducible] noncomputable def ec53021_2381_1_365 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_95 (ec53021_2381_1_181 P) (ec53021_2381_1_356 P)

@[reducible] noncomputable def ec53021_2381_1_366 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)

@[reducible] noncomputable def ec53021_2381_1_380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_105 (ec53021_2381_1_115 P) (ec53021_2381_1_365 P)

@[reducible] noncomputable def ec53021_2381_1_383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_114 ec53021_2381_1_15 (ec53021_2381_1_380 P)

@[reducible] noncomputable def ec53021_2381_1_386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_117 (ec53021_2381_1_109 P) (ec53021_2381_1_383 P)

@[reducible] noncomputable def ec53021_2381_1_387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_122 ec53021_2381_1_12 (ec53021_2381_1_386 P)

@[reducible] noncomputable def ec53021_2381_1_389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_124 (ec53021_2381_1_49 P) (ec53021_2381_1_387 P)

@[reducible] noncomputable def ec53021_2381_1_390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_128 ec53021_2381_1_14 (ec53021_2381_1_389 P)

@[reducible] noncomputable def ec53021_2381_1_392 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_132 ec53021_2381_1_16 (ec53021_2381_1_390 P)

@[reducible] noncomputable def ec53021_2381_1_394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) ec53021_2381_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) ec53021_2381_1_136 ec53021_2381_1_11 (ec53021_2381_1_392 P)

@[reducible] noncomputable def ec53021_2381_1_398 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)

@[reducible] noncomputable def ec53021_2566_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_2566_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_2566_1_4

@[reducible] noncomputable def ec53021_2566_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_6

@[reducible] noncomputable def ec53021_2566_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec53021_2566_1_0

@[reducible] noncomputable def ec53021_2566_1_21 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2566_1_7 P)

@[reducible] noncomputable def ec53021_2566_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_15

@[reducible] noncomputable def ec53021_2566_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_29

@[reducible] noncomputable def ec53021_2566_1_41 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec53021_2566_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec53021_2566_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) (nat_lit 1) ec53021_2566_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12325424))

@[reducible] noncomputable def ec53021_2566_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_35

@[reducible] noncomputable def ec53021_2566_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_43

@[reducible] noncomputable def ec53021_2566_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_45 (ec53021_2566_1_7 P)

@[reducible] noncomputable def ec53021_2566_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_46

@[reducible] noncomputable def ec53021_2566_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_50

@[reducible] noncomputable def ec53021_2566_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_51

@[reducible] noncomputable def ec53021_2566_1_54 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec53021_2566_1_57 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_49 P ec53021_2566_1_19

@[reducible] noncomputable def ec53021_2566_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_49 P ec53021_2566_1_18

@[reducible] noncomputable def ec53021_2566_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_52

@[reducible] noncomputable def ec53021_2566_1_61 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2566_1_58 P)

@[reducible] noncomputable def ec53021_2566_1_62 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2566_1_57 P)

@[reducible] noncomputable def ec53021_2566_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_60

@[reducible] noncomputable def ec53021_2566_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_63

@[reducible] noncomputable def ec53021_2566_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_64

@[reducible] noncomputable def ec53021_2566_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_65

@[reducible] noncomputable def ec53021_2566_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_45 (ec53021_2566_1_58 P) ec53021_2566_1_18

@[reducible] noncomputable def ec53021_2566_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_6 ec53021_2566_1_59 ec53021_2566_1_42

@[reducible] noncomputable def ec53021_2566_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2566_1_80 P)

@[reducible] noncomputable def ec53021_2566_1_98 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_2566_1_54 (ec53021_2566_1_57 P)

@[reducible] noncomputable def ec53021_2566_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2566_1_98 P)

@[reducible] noncomputable def ec53021_2566_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec53021_2566_1_98 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec53021_2566_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_2566_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec53021_2566_1_4 ec53021_2566_1_79 ec53021_2566_1_41

@[reducible] noncomputable def ec53021_2566_1_118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2566_1_14 ec53021_2566_1_107

@[reducible] noncomputable def ec53021_2566_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec53021_2566_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec53021_2566_1_0 (ec53021_2566_1_57 P) (ec53021_2566_1_105 P)

@[reducible] noncomputable def ec53021_2566_1_131 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_15 (ec53021_2566_1_85 P) ec53021_2566_1_83

@[reducible] noncomputable def ec53021_2566_1_134 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P)

@[reducible] noncomputable def ec53021_2566_1_152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_29 (ec53021_2566_1_61 P) (ec53021_2566_1_131 P)

@[reducible] noncomputable def ec53021_2566_1_158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_35 (ec53021_2566_1_62 P) (ec53021_2566_1_152 P)

@[reducible] noncomputable def ec53021_2566_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_43 (ec53021_2566_1_21 P) (ec53021_2566_1_158 P)

@[reducible] noncomputable def ec53021_2566_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_46 ec53021_2566_1_84 (ec53021_2566_1_164 P)

@[reducible] noncomputable def ec53021_2566_1_173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_50 (ec53021_2566_1_101 P) (ec53021_2566_1_170 P)

@[reducible] noncomputable def ec53021_2566_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_51 ec53021_2566_1_10 (ec53021_2566_1_173 P)

@[reducible] noncomputable def ec53021_2566_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_52 ec53021_2566_1_12 (ec53021_2566_1_174 P)

@[reducible] noncomputable def ec53021_2566_1_178 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_60 ec53021_2566_1_11 (ec53021_2566_1_176 P)

@[reducible] noncomputable def ec53021_2566_1_179 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_63 ec53021_2566_1_13 (ec53021_2566_1_178 P)

@[reducible] noncomputable def ec53021_2566_1_180 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_64 ec53021_2566_1_8 (ec53021_2566_1_179 P)

@[reducible] noncomputable def ec53021_2566_1_182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12325424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12325424) ec53021_2566_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12325424) ec53021_2566_1_65 ec53021_2566_1_9 (ec53021_2566_1_180 P)

@[reducible] noncomputable def ec53021_2566_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P)

variable {P} (r : Plan P)

namespace Plan

@[reducible] noncomputable def ec53021_2689_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_2 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.pad P r

@[reducible] noncomputable def ec53021_2689_1_3 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_2689_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_2689_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_1

@[reducible] noncomputable def ec53021_2689_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2689_1_5 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec53021_2689_1_17 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_3 P)

@[reducible] noncomputable def ec53021_2689_1_18 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_2 P r)

@[reducible] noncomputable def ec53021_2689_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2689_1_4

@[reducible] noncomputable def ec53021_2689_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_15

@[reducible] noncomputable def ec53021_2689_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_16 P)

@[reducible] noncomputable def ec53021_2689_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_25

@[reducible] noncomputable def ec53021_2689_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_32

@[reducible] noncomputable def ec53021_2689_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec53021_2689_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec53021_2689_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) (nat_lit 1) ec53021_2689_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119548600561724))

@[reducible] noncomputable def ec53021_2689_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_34

@[reducible] noncomputable def ec53021_2689_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_38

@[reducible] noncomputable def ec53021_2689_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_39

@[reducible] noncomputable def ec53021_2689_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_40

@[reducible] noncomputable def ec53021_2689_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2689_1_3 P) ec53021_2689_1_14

@[reducible] noncomputable def ec53021_2689_1_46 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_1 ec53021_2689_1_12 ec53021_2689_1_36

@[reducible] noncomputable def ec53021_2689_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_42

@[reducible] noncomputable def ec53021_2689_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_45 P)

@[reducible] noncomputable def ec53021_2689_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_48

@[reducible] noncomputable def ec53021_2689_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_52

@[reducible] noncomputable def ec53021_2689_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_54

@[reducible] noncomputable def ec53021_2689_1_59 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2689_1_27 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec53021_2689_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_57

@[reducible] noncomputable def ec53021_2689_1_61 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2689_1_27 ec53021_2689_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec53021_2689_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_60

@[reducible] noncomputable def ec53021_2689_1_64 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec53021_2689_1_61 P)

@[reducible] noncomputable def ec53021_2689_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_62

@[reducible] noncomputable def ec53021_2689_1_66 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_64 P)

@[reducible] noncomputable def ec53021_2689_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_65

@[reducible] noncomputable def ec53021_2689_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_67

@[reducible] noncomputable def ec53021_2689_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2689_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec53021_2689_1_4 ec53021_2689_1_55 ec53021_2689_1_35

@[reducible] noncomputable def ec53021_2689_1_79 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2689_1_27 (ec53021_2689_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_2689_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_79 P)

@[reducible] noncomputable def ec53021_2689_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_15 ec53021_2689_1_47 ec53021_2689_1_46

@[reducible] noncomputable def ec53021_2689_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2689_1_19 ec53021_2689_1_76

@[reducible] noncomputable def ec53021_2689_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_25 ec53021_2689_1_13 ec53021_2689_1_94

@[reducible] noncomputable def ec53021_2689_1_122 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2689_1_27 ec53021_2689_1_41 (ec53021_2689_1_79 P)

@[reducible] noncomputable def ec53021_2689_1_124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2689_1_122 P)

@[reducible] noncomputable def ec53021_2689_1_137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_32 (ec53021_2689_1_45 P) ec53021_2689_1_115

@[reducible] noncomputable def ec53021_2689_1_142 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_34 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_2689_1_137 P)

@[reducible] noncomputable def ec53021_2689_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_38 (ec53021_2689_1_49 P) (ec53021_2689_1_142 P)

@[reducible] noncomputable def ec53021_2689_1_169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_39 (ec53021_2689_1_17 P) (ec53021_2689_1_167 P)

@[reducible] noncomputable def ec53021_2689_1_178 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_40 (ec53021_2689_1_83 P) (ec53021_2689_1_169 P)

@[reducible] noncomputable def ec53021_2689_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_42 (ec53021_2689_1_66 P) (ec53021_2689_1_178 P)

@[reducible] noncomputable def ec53021_2689_1_184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_48 (ec53021_2689_1_11 P) (ec53021_2689_1_183 P)

@[reducible] noncomputable def ec53021_2689_1_187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_52 (ec53021_2689_1_61 P) (ec53021_2689_1_184 P)

@[reducible] noncomputable def ec53021_2689_1_188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_54 ec53021_2689_1_56 (ec53021_2689_1_187 P)

@[reducible] noncomputable def ec53021_2689_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_57 (ec53021_2689_1_26 P) (ec53021_2689_1_188 P)

@[reducible] noncomputable def ec53021_2689_1_194 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_60 (ec53021_2689_1_18 P r) (ec53021_2689_1_193 P)

@[reducible] noncomputable def ec53021_2689_1_195 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_62 (ec53021_2689_1_124 P) (ec53021_2689_1_194 P r)

@[reducible] noncomputable def ec53021_2689_1_196 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_65 ec53021_2689_1_9 (ec53021_2689_1_195 P r)

@[reducible] noncomputable def ec53021_2689_1_197 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119548600561724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119548600561724) ec53021_2689_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119548600561724) ec53021_2689_1_67 ec53021_2689_1_10 (ec53021_2689_1_196 P r)

@[reducible] noncomputable def ec53021_2689_1_201 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)

@[reducible] noncomputable def ec53021_2689_1_362 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_2 P r

@[reducible] noncomputable def ec53021_2797_1_1 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub P r

@[reducible] noncomputable def ec53021_2797_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_2797_1_15 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2797_1_1 P r)

@[reducible] noncomputable def ec53021_2797_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_2797_1_4

@[reducible] noncomputable def ec53021_2797_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_7

@[reducible] noncomputable def ec53021_2797_1_20 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2797_1_8 P)

@[reducible] noncomputable def ec53021_2797_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_18

@[reducible] noncomputable def ec53021_2797_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_25

@[reducible] noncomputable def ec53021_2797_1_32 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) (nat_lit 1) ec53021_2797_1_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3490800))

@[reducible] noncomputable def ec53021_2797_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_31

@[reducible] noncomputable def ec53021_2797_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec53021_2797_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec53021_2797_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_33

@[reducible] noncomputable def ec53021_2797_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2797_1_35 (ec53021_2797_1_8 P)

@[reducible] noncomputable def ec53021_2797_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_37

@[reducible] noncomputable def ec53021_2797_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_40

@[reducible] noncomputable def ec53021_2797_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_41

@[reducible] noncomputable def ec53021_2797_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2797_1_39 P ec53021_2797_1_13

@[reducible] noncomputable def ec53021_2797_1_46 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_7 ec53021_2797_1_22 ec53021_2797_1_32

@[reducible] noncomputable def ec53021_2797_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2797_1_39 P ec53021_2797_1_14

@[reducible] noncomputable def ec53021_2797_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_43

@[reducible] noncomputable def ec53021_2797_1_50 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2797_1_47 P)

@[reducible] noncomputable def ec53021_2797_1_51 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2797_1_45 P)

@[reducible] noncomputable def ec53021_2797_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_49

@[reducible] noncomputable def ec53021_2797_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_52

@[reducible] noncomputable def ec53021_2797_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_18 ec53021_2797_1_9 ec53021_2797_1_46

@[reducible] noncomputable def ec53021_2797_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2797_1_35 (ec53021_2797_1_47 P) ec53021_2797_1_14

@[reducible] noncomputable def ec53021_2797_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2797_1_73 P)

@[reducible] noncomputable def ec53021_2797_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_25 ec53021_2797_1_10 ec53021_2797_1_61

@[reducible] noncomputable def ec53021_2797_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec53021_2797_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec53021_2797_1_4 ec53021_2797_1_71 ec53021_2797_1_34

@[reducible] noncomputable def ec53021_2797_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2797_1_16 ec53021_2797_1_96

@[reducible] noncomputable def ec53021_2797_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_31 ec53021_2797_1_12 ec53021_2797_1_88

@[reducible] noncomputable def ec53021_2797_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_33 ec53021_2797_1_48 ec53021_2797_1_101

@[reducible] noncomputable def ec53021_2797_1_129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_37 (ec53021_2797_1_51 P) ec53021_2797_1_123

@[reducible] noncomputable def ec53021_2797_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_40 (ec53021_2797_1_20 P) (ec53021_2797_1_129 P)

@[reducible] noncomputable def ec53021_2797_1_137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_41 (ec53021_2797_1_80 P) (ec53021_2797_1_130 P)

@[reducible] noncomputable def ec53021_2797_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_43 (ec53021_2797_1_50 P) (ec53021_2797_1_137 P)

@[reducible] noncomputable def ec53021_2797_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_49 ec53021_2797_1_77 (ec53021_2797_1_139 P)

@[reducible] noncomputable def ec53021_2797_1_143 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3490800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3490800) ec53021_2797_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3490800) ec53021_2797_1_52 (ec53021_2797_1_15 P r) (ec53021_2797_1_141 P)

@[reducible] noncomputable def ec53021_2797_1_146 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3490800) ec53021_2797_1_53 (ec53021_2797_1_143 P r)

@[reducible] noncomputable def ec53021_2797_1_204 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_15 P r

@[reducible] noncomputable def ec53021_2797_1_206 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2797_1_1 P r

@[reducible] noncomputable def ec53021_2924_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_12 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub P r

@[reducible] noncomputable def ec53021_2924_1_13 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_2924_1_21 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec53021_2924_1_22 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_12 P r)

@[reducible] noncomputable def ec53021_2924_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_13 P)

@[reducible] noncomputable def ec53021_2924_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53021_2924_1_8

@[reducible] noncomputable def ec53021_2924_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_3

@[reducible] noncomputable def ec53021_2924_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_9

@[reducible] noncomputable def ec53021_2924_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2924_1_4

@[reducible] noncomputable def ec53021_2924_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_21 P)

@[reducible] noncomputable def ec53021_2924_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_28

@[reducible] noncomputable def ec53021_2924_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_2924_1_24 P)

@[reducible] noncomputable def ec53021_2924_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_30

@[reducible] noncomputable def ec53021_2924_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_48

@[reducible] noncomputable def ec53021_2924_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_46

@[reducible] noncomputable def ec53021_2924_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3058736))

@[reducible] noncomputable def ec53021_2924_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_52

@[reducible] noncomputable def ec53021_2924_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec53021_2924_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) (nat_lit 1) ec53021_2924_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 202000))

@[reducible] noncomputable def ec53021_2924_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_55

@[reducible] noncomputable def ec53021_2924_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_59

@[reducible] noncomputable def ec53021_2924_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_63

@[reducible] noncomputable def ec53021_2924_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_66 (ec53021_2924_1_13 P)

@[reducible] noncomputable def ec53021_2924_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_70

@[reducible] noncomputable def ec53021_2924_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_71

@[reducible] noncomputable def ec53021_2924_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_79

@[reducible] noncomputable def ec53021_2924_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_80

@[reducible] noncomputable def ec53021_2924_1_84 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_66 (ec53021_2924_1_21 P)

@[reducible] noncomputable def ec53021_2924_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_83

@[reducible] noncomputable def ec53021_2924_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_82

@[reducible] noncomputable def ec53021_2924_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_78 P ec53021_2924_1_23

@[reducible] noncomputable def ec53021_2924_1_92 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_78 P ec53021_2924_1_20

@[reducible] noncomputable def ec53021_2924_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_3 ec53021_2924_1_17 ec53021_2924_1_62

@[reducible] noncomputable def ec53021_2924_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_78 P ec53021_2924_1_26

@[reducible] noncomputable def ec53021_2924_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_90

@[reducible] noncomputable def ec53021_2924_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_89

@[reducible] noncomputable def ec53021_2924_1_97 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_9 (ec53021_2924_1_22 P r) ec53021_2924_1_58

@[reducible] noncomputable def ec53021_2924_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_94 P)

@[reducible] noncomputable def ec53021_2924_1_100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_91 P)

@[reducible] noncomputable def ec53021_2924_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_84 P ec53021_2924_1_25

@[reducible] noncomputable def ec53021_2924_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_92 P)

@[reducible] noncomputable def ec53021_2924_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_84 P ec53021_2924_1_29

@[reducible] noncomputable def ec53021_2924_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_96

@[reducible] noncomputable def ec53021_2924_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_95

@[reducible] noncomputable def ec53021_2924_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_104 P)

@[reducible] noncomputable def ec53021_2924_1_110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_101 P)

@[reducible] noncomputable def ec53021_2924_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_105

@[reducible] noncomputable def ec53021_2924_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_108

@[reducible] noncomputable def ec53021_2924_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_112

@[reducible] noncomputable def ec53021_2924_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_118

@[reducible] noncomputable def ec53021_2924_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_123

@[reducible] noncomputable def ec53021_2924_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_28 ec53021_2924_1_19 ec53021_2924_1_93

@[reducible] noncomputable def ec53021_2924_1_130 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_30 ec53021_2924_1_17 (ec53021_2924_1_97 P r)

@[reducible] noncomputable def ec53021_2924_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_127

@[reducible] noncomputable def ec53021_2924_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_132

@[reducible] noncomputable def ec53021_2924_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_138

@[reducible] noncomputable def ec53021_2924_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_142

@[reducible] noncomputable def ec53021_2924_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_2924_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec53021_2924_1_4 ec53021_2924_1_111 ec53021_2924_1_60

@[reducible] noncomputable def ec53021_2924_1_163 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_48 ec53021_2924_1_14 (ec53021_2924_1_130 P r)

@[reducible] noncomputable def ec53021_2924_1_169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_41 ec53021_2924_1_86 (ec53021_2924_1_92 P)

@[reducible] noncomputable def ec53021_2924_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_41 (ec53021_2924_1_94 P) (ec53021_2924_1_91 P)

@[reducible] noncomputable def ec53021_2924_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2924_1_32 ec53021_2924_1_150

@[reducible] noncomputable def ec53021_2924_1_178 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2924_1_41 ec53021_2924_1_87 (ec53021_2924_1_104 P)

@[reducible] noncomputable def ec53021_2924_1_181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_169 P)

@[reducible] noncomputable def ec53021_2924_1_184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_170 P)

@[reducible] noncomputable def ec53021_2924_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_178 P)

@[reducible] noncomputable def ec53021_2924_1_196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec53021_2924_1_178 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53021_2924_1_206 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_41 (ec53021_2924_1_178 P) (ec53021_2924_1_12 P r)

@[reducible] noncomputable def ec53021_2924_1_209 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2924_1_206 P r)

@[reducible] noncomputable def ec53021_2924_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_46 ec53021_2924_1_98 ec53021_2924_1_128

@[reducible] noncomputable def ec53021_2924_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_55 ec53021_2924_1_15 ec53021_2924_1_212

@[reducible] noncomputable def ec53021_2924_1_240 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_52 ec53021_2924_1_98 (ec53021_2924_1_163 P r)

@[reducible] noncomputable def ec53021_2924_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53021_2924_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53021_2924_1_8 (ec53021_2924_1_104 P) (ec53021_2924_1_196 P)

@[reducible] noncomputable def ec53021_2924_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53021_2924_1_27 (ec53021_2924_1_245 P)

@[reducible] noncomputable def ec53021_2924_1_260 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_59 ec53021_2924_1_19 (ec53021_2924_1_240 P r)

@[reducible] noncomputable def ec53021_2924_1_274 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_63 (ec53021_2924_1_102 P) ec53021_2924_1_238

@[reducible] noncomputable def ec53021_2924_1_276 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_70 ec53021_2924_1_15 (ec53021_2924_1_260 P r)

@[reducible] noncomputable def ec53021_2924_1_292 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_71 (ec53021_2924_1_24 P) (ec53021_2924_1_274 P)

@[reducible] noncomputable def ec53021_2924_1_303 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_79 (ec53021_2924_1_102 P) (ec53021_2924_1_276 P r)

@[reducible] noncomputable def ec53021_2924_1_310 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_82 (ec53021_2924_1_24 P) (ec53021_2924_1_303 P r)

@[reducible] noncomputable def ec53021_2924_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_80 (ec53021_2924_1_184 P) (ec53021_2924_1_292 P)

@[reducible] noncomputable def ec53021_2924_1_322 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_90) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_90 (ec53021_2924_1_110 P) (ec53021_2924_1_310 P r)

@[reducible] noncomputable def ec53021_2924_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_83 (ec53021_2924_1_99 P) (ec53021_2924_1_317 P)

@[reducible] noncomputable def ec53021_2924_1_326 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_95 (ec53021_2924_1_45 P) (ec53021_2924_1_322 P r)

@[reducible] noncomputable def ec53021_2924_1_333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_89 (ec53021_2924_1_100 P) (ec53021_2924_1_324 P)

@[reducible] noncomputable def ec53021_2924_1_335 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3058736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3058736) ec53021_2924_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3058736) ec53021_2924_1_108 ec53021_2924_1_120 (ec53021_2924_1_326 P r)

@[reducible] noncomputable def ec53021_2924_1_339 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3058736) ec53021_2924_1_113 (ec53021_2924_1_335 P r)

@[reducible] noncomputable def ec53021_2924_1_350 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_96 (ec53021_2924_1_209 P r) (ec53021_2924_1_333 P)

@[reducible] noncomputable def ec53021_2924_1_354 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_105 (ec53021_2924_1_189 P) (ec53021_2924_1_350 P r)

@[reducible] noncomputable def ec53021_2924_1_356 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_112 (ec53021_2924_1_22 P r) (ec53021_2924_1_354 P r)

@[reducible] noncomputable def ec53021_2924_1_359 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_118 (ec53021_2924_1_109 P) (ec53021_2924_1_356 P r)

@[reducible] noncomputable def ec53021_2924_1_360 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_123 ec53021_2924_1_16 (ec53021_2924_1_359 P r)

@[reducible] noncomputable def ec53021_2924_1_361 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_127 (ec53021_2924_1_45 P) (ec53021_2924_1_360 P r)

@[reducible] noncomputable def ec53021_2924_1_363 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_132 ec53021_2924_1_14 (ec53021_2924_1_361 P r)

@[reducible] noncomputable def ec53021_2924_1_366 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_138 ec53021_2924_1_120 (ec53021_2924_1_363 P r)

@[reducible] noncomputable def ec53021_2924_1_367 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202000) ec53021_2924_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202000) ec53021_2924_1_142 (ec53021_2924_1_181 P) (ec53021_2924_1_366 P r)

@[reducible] noncomputable def ec53021_2924_1_370 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202000) ec53021_2924_1_145 (ec53021_2924_1_367 P r)

@[reducible] noncomputable def ec53021_2924_1_577 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_12 P r

@[reducible] noncomputable def ec53021_2924_1_578 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_22 P r

@[reducible] noncomputable def ec53021_2924_1_587 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_206 P r

@[reducible] noncomputable def ec53021_2924_1_588 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2924_1_12 P r

@[reducible] noncomputable def ec53021_3195_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 194711389184) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000076) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec53021_3195_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95139456) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30376200) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443716) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756134916) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_50 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub P r

@[reducible] noncomputable def ec53021_3195_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53021_3195_1_18

@[reducible] noncomputable def ec53021_3195_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) ec53021_3195_1_35

@[reducible] noncomputable def ec53021_3195_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec53021_3195_1_2

@[reducible] noncomputable def ec53021_3195_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53021_3195_1_21

@[reducible] noncomputable def ec53021_3195_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443716) ec53021_3195_1_37

@[reducible] noncomputable def ec53021_3195_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) ec53021_3195_1_24

@[reducible] noncomputable def ec53021_3195_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) ec53021_3195_1_28

@[reducible] noncomputable def ec53021_3195_1_70 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_50 P r)

@[reducible] noncomputable def ec53021_3195_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) ec53021_3195_1_0

@[reducible] noncomputable def ec53021_3195_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) ec53021_3195_1_39

@[reducible] noncomputable def ec53021_3195_1_75 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)

@[reducible] noncomputable def ec53021_3195_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_3195_1_26

@[reducible] noncomputable def ec53021_3195_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_43

@[reducible] noncomputable def ec53021_3195_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000076) ec53021_3195_1_8

@[reducible] noncomputable def ec53021_3195_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53021_3195_1_36

@[reducible] noncomputable def ec53021_3195_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) ec53021_3195_1_48

@[reducible] noncomputable def ec53021_3195_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) ec53021_3195_1_34

@[reducible] noncomputable def ec53021_3195_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53021_3195_1_40

@[reducible] noncomputable def ec53021_3195_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) ec53021_3195_1_22

@[reducible] noncomputable def ec53021_3195_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) ec53021_3195_1_32

@[reducible] noncomputable def ec53021_3195_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756134916) ec53021_3195_1_41

@[reducible] noncomputable def ec53021_3195_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) ec53021_3195_1_38

@[reducible] noncomputable def ec53021_3195_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec53021_3195_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53021_3195_1_47

@[reducible] noncomputable def ec53021_3195_1_96 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec53021_3195_1_43

@[reducible] noncomputable def ec53021_3195_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) ec53021_3195_1_7

@[reducible] noncomputable def ec53021_3195_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53021_3195_1_5

@[reducible] noncomputable def ec53021_3195_1_109 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_12 (ec53021_3195_1_50 P r)

@[reducible] noncomputable def ec53021_3195_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53021_3195_1_82

@[reducible] noncomputable def ec53021_3195_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) ec53021_3195_1_87

@[reducible] noncomputable def ec53021_3195_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) ec53021_3195_1_97

@[reducible] noncomputable def ec53021_3195_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) ec53021_3195_1_83

@[reducible] noncomputable def ec53021_3195_1_133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_3195_1_75 P)

@[reducible] noncomputable def ec53021_3195_1_138 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_91 P)

@[reducible] noncomputable def ec53021_3195_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) ec53021_3195_1_69

@[reducible] noncomputable def ec53021_3195_1_148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53021_3195_1_75 P)

@[reducible] noncomputable def ec53021_3195_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) ec53021_3195_1_73

@[reducible] noncomputable def ec53021_3195_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53021_3195_1_63

@[reducible] noncomputable def ec53021_3195_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec53021_3195_1_75 P)

@[reducible] noncomputable def ec53021_3195_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53021_3195_1_58

@[reducible] noncomputable def ec53021_3195_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53021_3195_1_85

@[reducible] noncomputable def ec53021_3195_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_79

@[reducible] noncomputable def ec53021_3195_1_163 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec53021_3195_1_79

@[reducible] noncomputable def ec53021_3195_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) ec53021_3195_1_67

@[reducible] noncomputable def ec53021_3195_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) ec53021_3195_1_127

@[reducible] noncomputable def ec53021_3195_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161

@[reducible] noncomputable def ec53021_3195_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53021_3195_1_152

@[reducible] noncomputable def ec53021_3195_1_275 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53021_3195_1_138 P)

@[reducible] noncomputable def ec53021_3195_1_277 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) (ec53021_3195_1_91 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260))

@[reducible] noncomputable def ec53021_3195_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000076) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000076))

@[reducible] noncomputable def ec53021_3195_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10214441984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10214441984) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10214441984))

@[reducible] noncomputable def ec53021_3195_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2224200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2224200) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2224200))

@[reducible] noncomputable def ec53021_3195_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec53021_3195_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30376200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30376200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30376200) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30376200))

@[reducible] noncomputable def ec53021_3195_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95139456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95139456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95139456) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95139456))

@[reducible] noncomputable def ec53021_3195_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908790800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908790800) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908790800))

@[reducible] noncomputable def ec53021_3195_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec53021_3195_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec53021_3195_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec53021_3195_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17160236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17160236) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17160236))

@[reducible] noncomputable def ec53021_3195_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756134916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756134916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756134916) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756134916))

@[reducible] noncomputable def ec53021_3195_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14229188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14229188) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14229188))

@[reducible] noncomputable def ec53021_3195_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443716) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443716) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35443716))

@[reducible] noncomputable def ec53021_3195_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443720) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35443720))

@[reducible] noncomputable def ec53021_3195_1_333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec53021_3195_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec53021_3195_1_338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 194711389184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 194711389184) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 194711389184) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 194711389184))

@[reducible] noncomputable def ec53021_3195_1_344 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec53021_3195_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 167124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 167124) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 167124))

@[reducible] noncomputable def ec53021_3195_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 156884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 156884) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 156884))

@[reducible] noncomputable def ec53021_3195_1_361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3021024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3021024) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3021024))

@[reducible] noncomputable def ec53021_3195_1_363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245368988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245368988) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 245368988))

@[reducible] noncomputable def ec53021_3195_1_371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954395800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954395800) (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954395800))

@[reducible] noncomputable def ec53021_3195_1_437 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_132 (ec53021_3195_1_109 P r)

@[reducible] noncomputable def ec53021_3195_1_476 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P)

@[reducible] noncomputable def ec53021_3195_1_528 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_437 P r ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_532 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 64) (@instOfNatAtLeastTwo.{0} Real (nat_lit 64) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 63) (instOfNatNat (nat_lit 63))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 62) (instOfNatNat (nat_lit 62))))))

@[reducible] noncomputable def ec53021_3195_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_476 P ec53021_3195_1_99

@[reducible] noncomputable def ec53021_3195_1_536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_476 P ec53021_3195_1_98

@[reducible] noncomputable def ec53021_3195_1_537 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_476 P ec53021_3195_1_93

@[reducible] noncomputable def ec53021_3195_1_538 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53021_3195_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec53021_3195_1_21 ec53021_3195_1_54 ec53021_3195_1_334

@[reducible] noncomputable def ec53021_3195_1_539 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_43) :=
  ec53021_3195_1_96 ec53021_3195_1_54 ec53021_3195_1_333

@[reducible] noncomputable def ec53021_3195_1_540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53021_3195_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec53021_3195_1_40 ec53021_3195_1_53 ec53021_3195_1_300

@[reducible] noncomputable def ec53021_3195_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_476 P ec53021_3195_1_59

@[reducible] noncomputable def ec53021_3195_1_548 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_541 P)

@[reducible] noncomputable def ec53021_3195_1_555 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_536 P)

@[reducible] noncomputable def ec53021_3195_1_560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_535 P)

@[reducible] noncomputable def ec53021_3195_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_537 P)

@[reducible] noncomputable def ec53021_3195_1_564 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_536 P)

@[reducible] noncomputable def ec53021_3195_1_566 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53021_3195_1_535 P)

@[reducible] noncomputable def ec53021_3195_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_541 P)

@[reducible] noncomputable def ec53021_3195_1_575 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_12 (ec53021_3195_1_536 P)

@[reducible] noncomputable def ec53021_3195_1_578 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_560 P)

@[reducible] noncomputable def ec53021_3195_1_579 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_12 (ec53021_3195_1_541 P)

@[reducible] noncomputable def ec53021_3195_1_586 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_96 (ec53021_3195_1_138 P) ec53021_3195_1_333

@[reducible] noncomputable def ec53021_3195_1_593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2224200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) ec53021_3195_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2224200) ec53021_3195_1_0 ec53021_3195_1_208 ec53021_3195_1_295

@[reducible] noncomputable def ec53021_3195_1_594 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30376200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30376200) ec53021_3195_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30376200) ec53021_3195_1_33 ec53021_3195_1_208 ec53021_3195_1_303

@[reducible] noncomputable def ec53021_3195_1_595 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec53021_3195_1_575 P)

@[reducible] noncomputable def ec53021_3195_1_596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_579 P)

@[reducible] noncomputable def ec53021_3195_1_600 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53021_3195_1_570 P)

@[reducible] noncomputable def ec53021_3195_1_602 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec53021_3195_1_560 P)

@[reducible] noncomputable def ec53021_3195_1_628 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_579 P)

@[reducible] noncomputable def ec53021_3195_1_632 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53021_3195_1_595 P)

@[reducible] noncomputable def ec53021_3195_1_633 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_595 P)

@[reducible] noncomputable def ec53021_3195_1_634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53021_3195_1_596 P)

@[reducible] noncomputable def ec53021_3195_1_635 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_628 P)

@[reducible] noncomputable def ec53021_3195_1_664 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53021_3195_1_628 P)

@[reducible] noncomputable def ec53021_3195_1_665 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_132 (ec53021_3195_1_535 P)

@[reducible] noncomputable def ec53021_3195_1_682 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec53021_3195_1_579 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec53021_3195_1_711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_132 (ec53021_3195_1_579 P)

@[reducible] noncomputable def ec53021_3195_1_721 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec53021_3195_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec53021_3195_1_85 ec53021_3195_1_56 ec53021_3195_1_540

@[reducible] noncomputable def ec53021_3195_1_731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53021_3195_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec53021_3195_1_63 ec53021_3195_1_53 ec53021_3195_1_538

@[reducible] noncomputable def ec53021_3195_1_738 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_132 ec53021_3195_1_532 (ec53021_3195_1_91 P)

@[reducible] noncomputable def ec53021_3195_1_752 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_665 P ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_775 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_738 P)

@[reducible] noncomputable def ec53021_3195_1_778 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Inv.inv.{0} Real Real.instInv (ec53021_3195_1_738 P)

@[reducible] noncomputable def ec53021_3195_1_781 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_79) :=
  ec53021_3195_1_163 ec53021_3195_1_657

@[reducible] noncomputable def ec53021_3195_1_807 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_163 (ec53021_3195_1_75 P) (ec53021_3195_1_586 P)

@[reducible] noncomputable def ec53021_3195_1_812 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_778 P)

@[reducible] noncomputable def ec53021_3195_1_813 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_711 P ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_814 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10214441984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) ec53021_3195_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10214441984) ec53021_3195_1_24 (ec53021_3195_1_541 P) ec53021_3195_1_291

@[reducible] noncomputable def ec53021_3195_1_817 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14229188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) ec53021_3195_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14229188) ec53021_3195_1_7 ec53021_3195_1_549 ec53021_3195_1_325

@[reducible] noncomputable def ec53021_3195_1_822 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245368988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) ec53021_3195_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245368988) ec53021_3195_1_34 ec53021_3195_1_549 ec53021_3195_1_363

@[reducible] noncomputable def ec53021_3195_1_827 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53021_3195_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53021_3195_1_18 ec53021_3195_1_549 ec53021_3195_1_318

@[reducible] noncomputable def ec53021_3195_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17160236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) ec53021_3195_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17160236) ec53021_3195_1_22 ec53021_3195_1_549 ec53021_3195_1_322

@[reducible] noncomputable def ec53021_3195_1_832 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53021_3195_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53021_3195_1_36 ec53021_3195_1_549 ec53021_3195_1_313

@[reducible] noncomputable def ec53021_3195_1_833 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec53021_3195_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec53021_3195_1_47 ec53021_3195_1_549 ec53021_3195_1_344

@[reducible] noncomputable def ec53021_3195_1_834 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3021024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) ec53021_3195_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3021024) ec53021_3195_1_39 (ec53021_3195_1_560 P) ec53021_3195_1_361

@[reducible] noncomputable def ec53021_3195_1_836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 167124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) ec53021_3195_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 167124) ec53021_3195_1_48 (ec53021_3195_1_570 P) ec53021_3195_1_354

@[reducible] noncomputable def ec53021_3195_1_841 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908790800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) ec53021_3195_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908790800) ec53021_3195_1_35 (ec53021_3195_1_579 P) ec53021_3195_1_312

@[reducible] noncomputable def ec53021_3195_1_846 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954395800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) ec53021_3195_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954395800) ec53021_3195_1_38 (ec53021_3195_1_579 P) ec53021_3195_1_371

@[reducible] noncomputable def ec53021_3195_1_848 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) ec53021_3195_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443720) ec53021_3195_1_28 (ec53021_3195_1_579 P) ec53021_3195_1_330

@[reducible] noncomputable def ec53021_3195_1_852 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443716) ec53021_3195_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443716) ec53021_3195_1_37 (ec53021_3195_1_579 P) ec53021_3195_1_326

@[reducible] noncomputable def ec53021_3195_1_864 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721

@[reducible] noncomputable def ec53021_3195_1_871 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec53021_3195_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec53021_3195_1_26 ec53021_3195_1_631 ec53021_3195_1_316

@[reducible] noncomputable def ec53021_3195_1_875 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 156884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) ec53021_3195_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 156884) ec53021_3195_1_32 (ec53021_3195_1_628 P) ec53021_3195_1_357

@[reducible] noncomputable def ec53021_3195_1_879 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_132 (ec53021_3195_1_778 P)

@[reducible] noncomputable def ec53021_3195_1_909 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_879 P (ec53021_3195_1_50 P r)

@[reducible] noncomputable def ec53021_3195_1_910 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_248 (ec53021_3195_1_807 P)

@[reducible] noncomputable def ec53021_3195_1_917 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec53021_3195_1_152) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec53021_3195_1_152 ec53021_3195_1_55 ec53021_3195_1_731

@[reducible] noncomputable def ec53021_3195_1_919 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833

@[reducible] noncomputable def ec53021_3195_1_926 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_909 P r)

@[reducible] noncomputable def ec53021_3195_1_928 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_578 P (ec53021_3195_1_570 P)

@[reducible] noncomputable def ec53021_3195_1_941 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P)

@[reducible] noncomputable def ec53021_3195_1_943 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec53021_3195_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec53021_3195_1_2 (ec53021_3195_1_738 P) (ec53021_3195_1_277 P)

@[reducible] noncomputable def ec53021_3195_1_945 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_578 P ec53021_3195_1_580

@[reducible] noncomputable def ec53021_3195_1_947 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_909 P r)

@[reducible] noncomputable def ec53021_3195_1_949 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec53021_3195_1_109 P r) (ec53021_3195_1_738 P)

@[reducible] noncomputable def ec53021_3195_1_950 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_437 P r (ec53021_3195_1_778 P)

@[reducible] noncomputable def ec53021_3195_1_962 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ Real.exp (ec53021_3195_1_949 P r)

@[reducible] noncomputable def ec53021_3195_1_963 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_879 P ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_964 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_665 P (ec53021_3195_1_541 P)

@[reducible] noncomputable def ec53021_3195_1_966 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_635 P (ec53021_3195_1_560 P)

@[reducible] noncomputable def ec53021_3195_1_967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871

@[reducible] noncomputable def ec53021_3195_1_971 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53021_3195_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53021_3195_1_82 ec53021_3195_1_55 ec53021_3195_1_832

@[reducible] noncomputable def ec53021_3195_1_972 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_964 P)

@[reducible] noncomputable def ec53021_3195_1_973 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec53021_3195_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec53021_3195_1_58 ec53021_3195_1_56 ec53021_3195_1_827

@[reducible] noncomputable def ec53021_3195_1_974 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245368988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) ec53021_3195_1_84) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245368988) ec53021_3195_1_84 ec53021_3195_1_54 ec53021_3195_1_822

@[reducible] noncomputable def ec53021_3195_1_975 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53021_3195_1_964 P)

@[reducible] noncomputable def ec53021_3195_1_979 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_635 P ec53021_3195_1_580

@[reducible] noncomputable def ec53021_3195_1_980 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_962 P r)

@[reducible] noncomputable def ec53021_3195_1_988 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_964 P)

@[reducible] noncomputable def ec53021_3195_1_991 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_633 P) ec53021_3195_1_582

@[reducible] noncomputable def ec53021_3195_1_992 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3021024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) ec53021_3195_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3021024) ec53021_3195_1_73 (ec53021_3195_1_75 P) (ec53021_3195_1_834 P)

@[reducible] noncomputable def ec53021_3195_1_993 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_980 P r)

@[reducible] noncomputable def ec53021_3195_1_995 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 167124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) ec53021_3195_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 167124) ec53021_3195_1_83 (ec53021_3195_1_75 P) (ec53021_3195_1_836 P)

@[reducible] noncomputable def ec53021_3195_1_996 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_711 P (ec53021_3195_1_535 P)

@[reducible] noncomputable def ec53021_3195_1_1003 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14229188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) ec53021_3195_1_97) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14229188) ec53021_3195_1_97 (ec53021_3195_1_138 P) ec53021_3195_1_817

@[reducible] noncomputable def ec53021_3195_1_1006 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_996 P)

@[reducible] noncomputable def ec53021_3195_1_1009 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec53021_3195_1_996 P)

@[reducible] noncomputable def ec53021_3195_1_1013 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53021_3195_1_1014 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec53021_3195_1_1015 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

@[reducible] noncomputable def ec53021_3195_1_1016 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53021_3195_1_1017 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_996 P)

@[reducible] noncomputable def ec53021_3195_1_1018 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000076) ec53021_3195_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000076) ec53021_3195_1_8 (ec53021_3195_1_812 P) ec53021_3195_1_290

@[reducible] noncomputable def ec53021_3195_1_1019 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2224200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) ec53021_3195_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2224200) ec53021_3195_1_72 ec53021_3195_1_549 ec53021_3195_1_593

@[reducible] noncomputable def ec53021_3195_1_1021 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec53021_3195_1_1029 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec53021_3195_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec53021_3195_1_5 (ec53021_3195_1_541 P) (ec53021_3195_1_682 P)

@[reducible] noncomputable def ec53021_3195_1_1036 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P)

@[reducible] noncomputable def ec53021_3195_1_1038 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_1009 P)

@[reducible] noncomputable def ec53021_3195_1_1043 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53021_3195_1_1017 P)

@[reducible] noncomputable def ec53021_3195_1_1045 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_79) :=
  ec53021_3195_1_781 ec53021_3195_1_539

@[reducible] noncomputable def ec53021_3195_1_1057 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917

@[reducible] noncomputable def ec53021_3195_1_1068 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971

@[reducible] noncomputable def ec53021_3195_1_1069 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec53021_3195_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_781 (ec53021_3195_1_586 P)

@[reducible] noncomputable def ec53021_3195_1_1075 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973

@[reducible] noncomputable def ec53021_3195_1_1091 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P)

@[reducible] noncomputable def ec53021_3195_1_1097 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P)

@[reducible] noncomputable def ec53021_3195_1_1107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P)

@[reducible] noncomputable def ec53021_3195_1_1108 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_437 P r (ec53021_3195_1_963 P)

@[reducible] noncomputable def ec53021_3195_1_1125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec53021_3195_1_248 ec53021_3195_1_1045

@[reducible] noncomputable def ec53021_3195_1_1129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_711 P (ec53021_3195_1_752 P)

@[reducible] noncomputable def ec53021_3195_1_1134 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14229188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) ec53021_3195_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14229188) ec53021_3195_1_127 ec53021_3195_1_55 (ec53021_3195_1_1003 P)

@[reducible] noncomputable def ec53021_3195_1_1137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10214441984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) ec53021_3195_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10214441984) ec53021_3195_1_67 (ec53021_3195_1_570 P) (ec53021_3195_1_814 P)

@[reducible] noncomputable def ec53021_3195_1_1143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908790800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) ec53021_3195_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908790800) ec53021_3195_1_61 (ec53021_3195_1_535 P) (ec53021_3195_1_841 P)

@[reducible] noncomputable def ec53021_3195_1_1146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954395800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) ec53021_3195_1_90) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954395800) ec53021_3195_1_90 (ec53021_3195_1_535 P) (ec53021_3195_1_846 P)

@[reducible] noncomputable def ec53021_3195_1_1147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756134916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756134916) ec53021_3195_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756134916) ec53021_3195_1_41 (ec53021_3195_1_996 P) ec53021_3195_1_323

@[reducible] noncomputable def ec53021_3195_1_1148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17160236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) ec53021_3195_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17160236) ec53021_3195_1_86 (ec53021_3195_1_564 P) ec53021_3195_1_829

@[reducible] noncomputable def ec53021_3195_1_1151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) ec53021_3195_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443720) ec53021_3195_1_69 (ec53021_3195_1_541 P) (ec53021_3195_1_848 P)

@[reducible] noncomputable def ec53021_3195_1_1152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_248 (ec53021_3195_1_1069 P)

@[reducible] noncomputable def ec53021_3195_1_1160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 194711389184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 194711389184) ec53021_3195_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 194711389184) ec53021_3195_1_3 (ec53021_3195_1_1017 P) ec53021_3195_1_338

@[reducible] noncomputable def ec53021_3195_1_1165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95139456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95139456) ec53021_3195_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95139456) ec53021_3195_1_19 (ec53021_3195_1_1017 P) ec53021_3195_1_304

@[reducible] noncomputable def ec53021_3195_1_1171 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 156884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) ec53021_3195_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 156884) ec53021_3195_1_87 (ec53021_3195_1_570 P) (ec53021_3195_1_875 P)

@[reducible] noncomputable def ec53021_3195_1_1182 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)

@[reducible] noncomputable def ec53021_3195_1_1189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P)

@[reducible] noncomputable def ec53021_3195_1_1194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_988 P) ec53021_3195_1_582

@[reducible] noncomputable def ec53021_3195_1_1204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)

@[reducible] noncomputable def ec53021_3195_1_1213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P)

@[reducible] noncomputable def ec53021_3195_1_1232 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_143 (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


