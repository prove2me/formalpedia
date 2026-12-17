-- Prove2me | Definitions.hex_f8.hex_8f.Def_OAIQ844VE537
-- name    : OAIQ844VE537
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:23:20.586547+00:00
-- url     : https://prove2.me/theorems/f88f3952-a822-549b-a150-5fb188ba1307
-- title:
--   Definitions bundle OAIQ844VE537 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 669 declarations of OpenAI's Lean: 362 definitions and 307 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1000`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1011`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1013`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1043`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1045`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1047`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1059`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1066`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1069`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1070`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1073`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1076`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1080`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1081`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1082`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1092`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1095`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1113` and 322 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE520`, `OAIQ844VE523`, `OAIQ844VE526` and `OAIQ844VE527` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE549`, `OAIQ844VE550` and `OAIQ844VE553`.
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
import Definitions.hex_6f.hex_7b.Def_OAIQ844VE520
import Definitions.hex_e6.hex_72.Def_OAIQ844VE523
import Definitions.hex_d4.hex_57.Def_OAIQ844VE526
import Definitions.hex_c8.hex_d0.Def_OAIQ844VE527

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
theorem ec85815_5526_1_2380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_50 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_1043) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_1043 (ec85815_5526_1_50 f) (ec85815_5526_1_2071 P C f) (ec85815_5526_1_2282 P C f)

omit hf hc in
theorem ec85815_5526_1_2829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_72 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_823) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_823 (ec85815_5526_1_72 P) (ec85815_5526_1_2001 P C f) (ec85815_5526_1_2785 P C f)

omit hf hc in
theorem ec85815_5526_1_2879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_167 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_790) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_790 (ec85815_5526_1_167 P) (ec85815_5526_1_1996 P C f) (ec85815_5526_1_2827 P C f)

omit hf hc in
theorem ec85815_5526_1_3011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_108 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_676) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_676 (ec85815_5526_1_108 P) (ec85815_5526_1_1909 P C f) (ec85815_5526_1_2999 P C f)

omit hf hc in
theorem ec85815_5526_1_3013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_108 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_676) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_676 (ec85815_5526_1_108 P) (ec85815_5526_1_1909 P C f) (ec85815_5526_1_2999 P C f)

omit hf hc in
theorem ec85815_5526_1_3095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_684 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_483) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_483 (ec85815_5526_1_684 P) (ec85815_5526_1_1641 P) (ec85815_5526_1_3088 P C f)

omit hf hc in
theorem ec85815_5526_1_3102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_705 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_474) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_474 (ec85815_5526_1_705 P) (ec85815_5526_1_1524 P) (ec85815_5526_1_3093 P C f)

omit hf hc in
theorem ec85815_5526_1_3103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_705 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_474) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_474 (ec85815_5526_1_705 P) (ec85815_5526_1_1524 P) (ec85815_5526_1_3093 P C f)

omit hf hc in
theorem ec85815_5526_1_3114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_441) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_441 (ec85815_5526_1_103 P) (ec85815_5526_1_1452 P) (ec85815_5526_1_3104 P C f)

omit hf hc in
theorem ec85815_5526_1_3124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_529 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_411) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_411 (ec85815_5526_1_529 P) (ec85815_5526_1_1254 P) (ec85815_5526_1_3115 P C f)

omit hf hc in
theorem ec85815_5526_1_3165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_115 ec85815_5526_1_519 ec85815_5526_1_507 (ec85815_5526_1_3154 P C f)

omit hf hc in
theorem ec85815_5526_1_3191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 459069005434532)) (ec85815_5526_1_3177 P C f)

omit hf hc in
theorem ec85815_5526_1_3480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f

omit hf hc in
theorem ec85815_5526_1_3481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f

omit hf hc in
theorem ec85815_5526_1_3484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1342 P C f) (ec85815_5526_1_914 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_3482 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1342 P C f) (ec85815_5526_1_914 P C))) ↦ ec85815_5526_1_949 P C (ec85815_5526_1_3482 P C f) (ec85815_5526_1_1764 P C) (ec85815_5526_1_3483 P C f h)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec82752_1634_1_20 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

@[reducible] noncomputable def ec82752_1634_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_98

@[reducible] noncomputable def ec82752_1634_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_98

@[reducible] noncomputable def ec82752_1634_1_146 :
    Nat :=
  ec82752_1634_1_113 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_152 :
    Nat :=
  ec82752_1634_1_122 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_147

@[reducible] noncomputable def ec82752_1634_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_143

@[reducible] noncomputable def ec82752_1634_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_148

@[reducible] noncomputable def ec82752_1634_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_148

@[reducible] noncomputable def ec82752_1634_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_137

@[reducible] noncomputable def ec82752_1634_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_130

@[reducible] noncomputable def ec82752_1634_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_137

@[reducible] noncomputable def ec82752_1634_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_147

@[reducible] noncomputable def ec82752_1634_1_188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_130

@[reducible] noncomputable def ec82752_1634_1_190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_143

@[reducible] noncomputable def ec82752_1634_1_192 :
    Nat :=
  ec82752_1634_1_122 ec82752_1634_1_53

@[reducible] noncomputable def ec82752_1634_1_195 :
    Nat :=
  ec82752_1634_1_183 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_197 :
    Nat :=
  ec82752_1634_1_166 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_198 :
    Nat :=
  ec82752_1634_1_169 (nat_lit 1)

theorem ec82752_1634_1_202 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) ec82752_1634_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec82752_1634_1_130

theorem ec82752_1634_1_203 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) ec82752_1634_1_147), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 s ec82752_1634_1_147 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec82752_1634_1_147

@[reducible] noncomputable def ec82752_1634_1_207 :
    Nat :=
  ec82752_1634_1_184 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_208 :
    Nat :=
  ec82752_1634_1_190 (nat_lit 1)

theorem ec82752_1634_1_209 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_1634_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec82752_1634_1_148

theorem ec82752_1634_1_211 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_1634_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec82752_1634_1_148

theorem ec82752_1634_1_214 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_1634_1_148), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 s ec82752_1634_1_148 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec82752_1634_1_148

@[reducible] noncomputable def ec82752_1634_1_215 :
    Nat :=
  ec82752_1634_1_113 ec82752_1634_1_53

@[reducible] noncomputable def ec82752_1634_1_217 :
    Nat :=
  ec82752_1634_1_180 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_218 :
    Nat :=
  ec82752_1634_1_177 (nat_lit 1)

theorem ec82752_1634_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) ec82752_1634_1_147) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec82752_1634_1_147

theorem ec82752_1634_1_221 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) ec82752_1634_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec82752_1634_1_130

theorem ec82752_1634_1_226 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) ec82752_1634_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec82752_1634_1_130

theorem ec82752_1634_1_228 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) ec82752_1634_1_147) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 503944) ec82752_1634_1_147 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec82752_1634_1_147

@[reducible] noncomputable def ec82752_1634_1_229 :
    Nat :=
  ec82752_1634_1_188 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_231 :
    Nat :=
  Nat.mul (nat_lit 70) ec82752_1634_1_152

theorem ec82752_1634_1_232 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_1634_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec82752_1634_1_148

@[reducible] noncomputable def ec82752_1634_1_234 :
    Nat :=
  ec82752_1634_1_170 (nat_lit 1)

theorem ec82752_1634_1_235 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) ec82752_1634_1_147) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec82752_1634_1_147

theorem ec82752_1634_1_237 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) ec82752_1634_1_130) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 850232) ec82752_1634_1_130 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec82752_1634_1_130

theorem ec82752_1634_1_238 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) ec82752_1634_1_147) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec82752_1634_1_147

@[reducible] noncomputable def ec82752_1634_1_242 :
    Nat :=
  ec82752_1634_1_173 (nat_lit 1)

theorem ec82752_1634_1_243 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) ec82752_1634_1_130), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 s ec82752_1634_1_130 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec82752_1634_1_130

theorem ec82752_1634_1_244 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_1634_1_148) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec82752_1634_1_148 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec82752_1634_1_148

@[reducible] noncomputable def ec82752_1634_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_204

@[reducible] noncomputable def ec82752_1634_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_204

@[reducible] noncomputable def ec82752_1634_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_220

@[reducible] noncomputable def ec82752_1634_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_220

@[reducible] noncomputable def ec82752_1634_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_233

@[reducible] noncomputable def ec82752_1634_1_253 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_233

@[reducible] noncomputable def ec82752_1634_1_255 :
    Nat :=
  ec82752_1634_1_190 ec82752_1634_1_52

@[reducible] noncomputable def ec82752_1634_1_256 :
    Nat :=
  Nat.mul (nat_lit 3519) ec82752_1634_1_242

@[reducible] noncomputable def ec82752_1634_1_257 :
    Nat :=
  ec82752_1634_1_183 ec82752_1634_1_41

theorem ec82752_1634_1_259 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec82752_1634_1_233) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 55670000) ec82752_1634_1_233 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec82752_1634_1_233

@[reducible] noncomputable def ec82752_1634_1_261 :
    Nat :=
  ec82752_1634_1_249 (nat_lit 1)

theorem ec82752_1634_1_262 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) ec82752_1634_1_204) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec82752_1634_1_204

@[reducible] noncomputable def ec82752_1634_1_263 :
    Nat :=
  ec82752_1634_1_177 ec82752_1634_1_41

theorem ec82752_1634_1_264 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec82752_1634_1_233), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 s ec82752_1634_1_233 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec82752_1634_1_233

@[reducible] noncomputable def ec82752_1634_1_265 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_1634_1_218

@[reducible] noncomputable def ec82752_1634_1_269 :
    Nat :=
  ec82752_1634_1_253 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_270 :
    Nat :=
  Nat.mul (nat_lit 20493) ec82752_1634_1_207

@[reducible] noncomputable def ec82752_1634_1_272 :
    Nat :=
  ec82752_1634_1_188 ec82752_1634_1_30

theorem ec82752_1634_1_273 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec82752_1634_1_233) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_233 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec82752_1634_1_233

@[reducible] noncomputable def ec82752_1634_1_274 :
    Nat :=
  Nat.mul (nat_lit 3519) ec82752_1634_1_208

@[reducible] noncomputable def ec82752_1634_1_277 :
    Nat :=
  Nat.mul (nat_lit 3519) ec82752_1634_1_234

@[reducible] noncomputable def ec82752_1634_1_278 :
    Nat :=
  ec82752_1634_1_166 ec82752_1634_1_23

theorem ec82752_1634_1_280 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) ec82752_1634_1_204) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_204 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec82752_1634_1_204

@[reducible] noncomputable def ec82752_1634_1_282 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_215

theorem ec82752_1634_1_283 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) ec82752_1634_1_204) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 10725960) ec82752_1634_1_204 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec82752_1634_1_204

@[reducible] noncomputable def ec82752_1634_1_284 :
    Nat :=
  ec82752_1634_1_173 ec82752_1634_1_46

theorem ec82752_1634_1_288 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec82752_1634_1_233) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec82752_1634_1_233

@[reducible] noncomputable def ec82752_1634_1_289 :
    Nat :=
  ec82752_1634_1_247 (nat_lit 1)

theorem ec82752_1634_1_292 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) ec82752_1634_1_204), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 s ec82752_1634_1_204 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec82752_1634_1_204

@[reducible] noncomputable def ec82752_1634_1_293 :
    Nat :=
  ec82752_1634_1_169 ec82752_1634_1_52

@[reducible] noncomputable def ec82752_1634_1_295 :
    Nat :=
  ec82752_1634_1_180 ec82752_1634_1_30

@[reducible] noncomputable def ec82752_1634_1_297 :
    Nat :=
  ec82752_1634_1_250 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_298 :
    Nat :=
  ec82752_1634_1_184 ec82752_1634_1_23

theorem ec82752_1634_1_299 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) ec82752_1634_1_204) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_204 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec82752_1634_1_204

theorem ec82752_1634_1_303 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec82752_1634_1_233) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_233 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec82752_1634_1_233

@[reducible] noncomputable def ec82752_1634_1_304 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_1634_1_197

@[reducible] noncomputable def ec82752_1634_1_305 :
    Nat :=
  ec82752_1634_1_170 ec82752_1634_1_46

@[reducible] noncomputable def ec82752_1634_1_307 :
    Nat :=
  ec82752_1634_1_252 (nat_lit 1)

theorem ec82752_1634_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_1634_1_39 P) ec82752_1634_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec82752_1634_1_39 P) ec82752_1634_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1

@[reducible] noncomputable def ec82752_1634_1_317 :
    Nat → Nat :=
  Nat.add ec82752_1634_1_256

@[reducible] noncomputable def ec82752_1634_1_318 :
    Nat → Nat :=
  Nat.add ec82752_1634_1_304

@[reducible] noncomputable def ec82752_1634_1_328 :
    Nat :=
  ec82752_1634_1_177 ec82752_1634_1_93

@[reducible] noncomputable def ec82752_1634_1_330 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_261

@[reducible] noncomputable def ec82752_1634_1_332 :
    Nat :=
  ec82752_1634_1_253 ec82752_1634_1_25

@[reducible] noncomputable def ec82752_1634_1_333 :
    Nat :=
  ec82752_1634_1_249 ec82752_1634_1_37

@[reducible] noncomputable def ec82752_1634_1_335 :
    Nat :=
  Nat.mul (nat_lit 20493) ec82752_1634_1_272

@[reducible] noncomputable def ec82752_1634_1_337 :
    Nat :=
  ec82752_1634_1_190 ec82752_1634_1_78

@[reducible] noncomputable def ec82752_1634_1_338 :
    Nat :=
  ec82752_1634_1_180 ec82752_1634_1_87

@[reducible] noncomputable def ec82752_1634_1_339 :
    Nat :=
  ec82752_1634_1_183 ec82752_1634_1_93

@[reducible] noncomputable def ec82752_1634_1_340 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_257

@[reducible] noncomputable def ec82752_1634_1_342 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_1634_1_298

@[reducible] noncomputable def ec82752_1634_1_343 :
    Nat :=
  ec82752_1634_1_251 ec82752_1634_1_0

@[reducible] noncomputable def ec82752_1634_1_345 :
    Nat :=
  ec82752_1634_1_169 ec82752_1634_1_78

@[reducible] noncomputable def ec82752_1634_1_347 :
    Nat :=
  Nat.mul (nat_lit 7) ec82752_1634_1_261

@[reducible] noncomputable def ec82752_1634_1_351 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_1634_1_305

@[reducible] noncomputable def ec82752_1634_1_353 :
    Nat :=
  ec82752_1634_1_247 ec82752_1634_1_37

@[reducible] noncomputable def ec82752_1634_1_354 :
    Nat :=
  ec82752_1634_1_170 ec82752_1634_1_79

@[reducible] noncomputable def ec82752_1634_1_355 :
    Nat :=
  ec82752_1634_1_166 ec82752_1634_1_101

@[reducible] noncomputable def ec82752_1634_1_356 :
    Nat :=
  ec82752_1634_1_184 ec82752_1634_1_101

@[reducible] noncomputable def ec82752_1634_1_357 :
    Nat :=
  Nat.mul (nat_lit 263925) ec82752_1634_1_289

@[reducible] noncomputable def ec82752_1634_1_358 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_1634_1_284

@[reducible] noncomputable def ec82752_1634_1_359 :
    Nat :=
  ec82752_1634_1_188 ec82752_1634_1_87

@[reducible] noncomputable def ec82752_1634_1_360 :
    Nat :=
  ec82752_1634_1_173 ec82752_1634_1_79

@[reducible] noncomputable def ec82752_1634_1_361 :
    Nat :=
  ec82752_1634_1_252 ec82752_1634_1_25

@[reducible] noncomputable def ec82752_1634_1_362 :
    Nat :=
  Nat.mul (nat_lit 6400) ec82752_1634_1_269

theorem ec82752_1634_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_39 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_1634_1_39 P) ec82752_1634_1_83)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_1634_1_39 P) ec82752_1634_1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec82752_1634_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_39 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_39 P) → @LE.le.{0} Real Real.instLE (ec82752_1634_1_39 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_1634_1_39 P) ec82752_1634_1_83) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec82752_1634_1_39 P) ec82752_1634_1_83 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec82752_1634_1_367 :
    Nat → Nat :=
  Nat.add ec82752_1634_1_357

@[reducible] noncomputable def ec82752_1634_1_371 :
    Nat → Nat :=
  Nat.add ec82752_1634_1_333

theorem ec82752_1634_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_1634_1_39 P) ec82752_1634_1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec82752_1634_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_39 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_365 P).2.1

@[reducible] noncomputable def ec82752_1634_1_374 :
    Nat :=
  Nat.add ec82752_1634_1_353 (nat_lit 0)

@[reducible] noncomputable def ec82752_1634_1_375 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_356

@[reducible] noncomputable def ec82752_1634_1_377 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_1634_1_360

@[reducible] noncomputable def ec82752_1634_1_378 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_1634_1_345

@[reducible] noncomputable def ec82752_1634_1_380 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_1634_1_361

@[reducible] noncomputable def ec82752_1634_1_381 :
    Nat :=
  Nat.mul (nat_lit 12800) ec82752_1634_1_338

@[reducible] noncomputable def ec82752_1634_1_383 :
    Nat :=
  ec82752_1634_1_253 ec82752_1634_1_84

@[reducible] noncomputable def ec82752_1634_1_385 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_1634_1_354

@[reducible] noncomputable def ec82752_1634_1_387 :
    Nat :=
  Nat.mul (nat_lit 594) ec82752_1634_1_355

@[reducible] noncomputable def ec82752_1634_1_389 :
    Nat :=
  ec82752_1634_1_252 ec82752_1634_1_84

@[reducible] noncomputable def ec82752_1634_1_391 :
    Nat :=
  Nat.mul (nat_lit 6) ec82752_1634_1_359

@[reducible] noncomputable def ec82752_1634_1_393 :
    Nat :=
  Nat.mul (nat_lit 300) ec82752_1634_1_337

@[reducible] noncomputable def ec82752_1634_1_394 :
    Nat :=
  Nat.mul (nat_lit 61479) ec82752_1634_1_361

@[reducible] noncomputable def ec82752_1634_1_395 :
    Nat :=
  ec82752_1634_1_249 ec82752_1634_1_110

@[reducible] noncomputable def ec82752_1634_1_398 :
    Nat :=
  ec82752_1634_1_247 ec82752_1634_1_110

@[reducible] noncomputable def ec82752_1634_1_399 :
    Nat :=
  ec82752_1634_1_250 ec82752_1634_1_95

@[reducible] noncomputable def ec82752_1634_1_400 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec82752_1634_1_330

@[reducible] noncomputable def ec82752_1634_1_401 :
    Nat → Nat :=
  Nat.add ec82752_1634_1_391

@[reducible] noncomputable def ec82752_1634_1_404 :
    Nat :=
  ec82752_1634_1_247 ec82752_1634_1_155

@[reducible] noncomputable def ec82752_1634_1_406 :
    Nat :=
  Nat.mul (nat_lit 64) ec82752_1634_1_395

@[reducible] noncomputable def ec82752_1634_1_408 :
    Nat :=
  ec82752_1634_1_253 ec82752_1634_1_157

@[reducible] noncomputable def ec82752_1634_1_411 :
    Nat :=
  Nat.mul (nat_lit 10) ec82752_1634_1_398

@[reducible] noncomputable def ec82752_1634_1_416 :
    Nat :=
  ec82752_1634_1_252 ec82752_1634_1_157

@[reducible] noncomputable def ec82752_1634_1_417 :
    Nat :=
  ec82752_1634_1_250 ec82752_1634_1_154

@[reducible] noncomputable def ec82752_1634_1_418 :
    Nat :=
  ec82752_1634_1_251 ec82752_1634_1_154

@[reducible] noncomputable def ec82752_1634_1_420 :
    Nat :=
  ec82752_1634_1_249 ec82752_1634_1_155

@[reducible] noncomputable def ec82752_1634_1_422 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec82752_1634_1_374

@[reducible] noncomputable def ec82752_1634_1_423 :
    Nat :=
  Nat.mul (nat_lit 6) ec82752_1634_1_416

@[reducible] noncomputable def ec82752_1634_1_428 :
    Nat :=
  Nat.mul (nat_lit 2) ec82752_1634_1_418

@[reducible] noncomputable def ec82752_1634_1_429 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_408

@[reducible] noncomputable def ec82752_1634_1_436 :
    Nat → Nat :=
  Nat.add ec82752_1634_1_422

@[reducible] noncomputable def ec82752_1634_1_442 :
    Nat :=
  Nat.mul (nat_lit 64) ec82752_1634_1_420

theorem ec82752_1634_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_1634_1_452 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_452 P))) (ec82752_1634_1_452 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_1634_1_452 P)

theorem ec82752_1634_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_452 P))) (ec82752_1634_1_452 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_460 P).2

@[reducible] noncomputable def ec82752_1634_1_496 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_489

@[reducible] noncomputable def ec82752_1634_1_497 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_482

@[reducible] noncomputable def ec82752_1634_1_500 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_489

@[reducible] noncomputable def ec82752_1634_1_501 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_482

@[reducible] noncomputable def ec82752_1634_1_504 :
    Nat :=
  ec82752_1634_1_497 (nat_lit 1)

theorem ec82752_1634_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_466 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_466 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_1634_1_466 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_1634_1_466 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_466 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_466 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_1634_1_466 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_1634_1_466 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_466 P) → @LE.le.{0} Real Real.instLE (ec82752_1634_1_466 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_466 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_466 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec82752_1634_1_506 :
    Nat :=
  ec82752_1634_1_501 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_507 :
    Nat :=
  ec82752_1634_1_500 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_510 :
    Nat :=
  ec82752_1634_1_401 ec82752_1634_1_217

@[reducible] noncomputable def ec82752_1634_1_511 :
    Nat :=
  Nat.add ec82752_1634_1_284 ec82752_1634_1_354

@[reducible] noncomputable def ec82752_1634_1_514 :
    Nat :=
  Nat.add ec82752_1634_1_265 ec82752_1634_1_340

@[reducible] noncomputable def ec82752_1634_1_519 :
    Nat :=
  ec82752_1634_1_496 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_520 :
    Nat :=
  ec82752_1634_1_317 ec82752_1634_1_351

@[reducible] noncomputable def ec82752_1634_1_521 :
    Nat :=
  Nat.add ec82752_1634_1_263 ec82752_1634_1_339

@[reducible] noncomputable def ec82752_1634_1_522 :
    Nat :=
  Nat.add ec82752_1634_1_360 ec82752_1634_1_305

@[reducible] noncomputable def ec82752_1634_1_526 :
    Nat :=
  Nat.add ec82752_1634_1_393 ec82752_1634_1_293

@[reducible] noncomputable def ec82752_1634_1_528 :
    Nat :=
  Nat.add ec82752_1634_1_274 ec82752_1634_1_378

@[reducible] noncomputable def ec82752_1634_1_531 :
    Nat :=
  ec82752_1634_1_317 ec82752_1634_1_385

@[reducible] noncomputable def ec82752_1634_1_532 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec82752_1634_1_504

@[reducible] noncomputable def ec82752_1634_1_533 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_29

@[reducible] noncomputable def ec82752_1634_1_534 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_16

@[reducible] noncomputable def ec82752_1634_1_535 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_506

@[reducible] noncomputable def ec82752_1634_1_538 :
    Nat :=
  ec82752_1634_1_318 ec82752_1634_1_375

@[reducible] noncomputable def ec82752_1634_1_539 :
    Nat :=
  Nat.mul (nat_lit 70) ec82752_1634_1_506

@[reducible] noncomputable def ec82752_1634_1_541 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_16

theorem ec82752_1634_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec82752_1634_1_475) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec82752_1634_1_475 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec82752_1634_1_545 :
    Nat :=
  ec82752_1634_1_26 ec82752_1634_1_511

@[reducible] noncomputable def ec82752_1634_1_548 :
    Nat :=
  ec82752_1634_1_26 ec82752_1634_1_522

@[reducible] noncomputable def ec82752_1634_1_549 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_521

@[reducible] noncomputable def ec82752_1634_1_553 :
    Nat :=
  ec82752_1634_1_38 ec82752_1634_1_510

@[reducible] noncomputable def ec82752_1634_1_556 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec82752_1634_1_534

@[reducible] noncomputable def ec82752_1634_1_558 :
    Nat :=
  Nat.add ec82752_1634_1_387 ec82752_1634_1_342

@[reducible] noncomputable def ec82752_1634_1_560 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_97

@[reducible] noncomputable def ec82752_1634_1_561 :
    Nat :=
  Nat.mul (nat_lit 70) ec82752_1634_1_541

@[reducible] noncomputable def ec82752_1634_1_562 :
    Nat :=
  Nat.add ec82752_1634_1_394 ec82752_1634_1_362

theorem ec82752_1634_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), (@LE.le.{0} Real Real.instLE (ec82752_1634_1_447 P) ec82752_1634_1_165 → False) → @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec82752_1634_1_447 P) ec82752_1634_1_165

@[reducible] noncomputable def ec82752_1634_1_564 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_541

@[reducible] noncomputable def ec82752_1634_1_569 :
    Nat :=
  Nat.add ec82752_1634_1_335 ec82752_1634_1_381

@[reducible] noncomputable def ec82752_1634_1_575 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_90

@[reducible] noncomputable def ec82752_1634_1_578 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_97

@[reducible] noncomputable def ec82752_1634_1_582 :
    Nat :=
  ec82752_1634_1_58 ec82752_1634_1_538

@[reducible] noncomputable def ec82752_1634_1_586 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2767011611056432742329)) ec82752_1634_1_535

@[reducible] noncomputable def ec82752_1634_1_587 :
    Nat :=
  ec82752_1634_1_26 ec82752_1634_1_526

@[reducible] noncomputable def ec82752_1634_1_589 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec82752_1634_1_528

@[reducible] noncomputable def ec82752_1634_1_595 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_141

@[reducible] noncomputable def ec82752_1634_1_597 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_134

@[reducible] noncomputable def ec82752_1634_1_601 :
    Nat :=
  Nat.add ec82752_1634_1_428 ec82752_1634_1_297

@[reducible] noncomputable def ec82752_1634_1_605 :
    Nat :=
  Nat.add ec82752_1634_1_411 ec82752_1634_1_347

@[reducible] noncomputable def ec82752_1634_1_607 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_134

@[reducible] noncomputable def ec82752_1634_1_608 :
    Nat :=
  Nat.add ec82752_1634_1_423 ec82752_1634_1_307

@[reducible] noncomputable def ec82752_1634_1_613 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_141

theorem ec82752_1634_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (b : Real), (@LE.le.{0} Real Real.instLE (ec82752_1634_1_590 P) b → False) → @LT.lt.{0} Real Real.instLT b (ec82752_1634_1_590 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec82752_1634_1_590 P)

@[reducible] noncomputable def ec82752_1634_1_623 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598

@[reducible] noncomputable def ec82752_1634_1_625 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_562

@[reducible] noncomputable def ec82752_1634_1_626 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4611686018427387903929)) ec82752_1634_1_564

theorem ec82752_1634_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_1634_1_611 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_611 P))) (ec82752_1634_1_611 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_1634_1_611 P)

@[reducible] noncomputable def ec82752_1634_1_631 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598

@[reducible] noncomputable def ec82752_1634_1_632 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_558

@[reducible] noncomputable def ec82752_1634_1_634 :
    Nat :=
  ec82752_1634_1_44 ec82752_1634_1_569

theorem ec82752_1634_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_611 P))) (ec82752_1634_1_611 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_630 P).2

@[reducible] noncomputable def ec82752_1634_1_637 :
    Nat :=
  ec82752_1634_1_623 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_644 :
    Nat :=
  Nat.add ec82752_1634_1_417 ec82752_1634_1_399

@[reducible] noncomputable def ec82752_1634_1_646 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_597

@[reducible] noncomputable def ec82752_1634_1_647 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_194

@[reducible] noncomputable def ec82752_1634_1_648 :
    Nat :=
  ec82752_1634_1_367 ec82752_1634_1_442

@[reducible] noncomputable def ec82752_1634_1_649 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_212

@[reducible] noncomputable def ec82752_1634_1_650 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_194

@[reducible] noncomputable def ec82752_1634_1_651 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_212

@[reducible] noncomputable def ec82752_1634_1_655 :
    Nat :=
  Nat.mul (nat_lit 2) ec82752_1634_1_607

@[reducible] noncomputable def ec82752_1634_1_656 :
    Nat :=
  ec82752_1634_1_631 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_662 :
    Nat :=
  ec82752_1634_1_13 ec82752_1634_1_605

@[reducible] noncomputable def ec82752_1634_1_664 :
    Nat :=
  Nat.add ec82752_1634_1_380 ec82752_1634_1_429

@[reducible] noncomputable def ec82752_1634_1_665 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_656

@[reducible] noncomputable def ec82752_1634_1_667 :
    Nat :=
  Nat.mul (nat_lit 2) ec82752_1634_1_647

@[reducible] noncomputable def ec82752_1634_1_670 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_279

@[reducible] noncomputable def ec82752_1634_1_671 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec82752_1634_1_637

@[reducible] noncomputable def ec82752_1634_1_674 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_650

@[reducible] noncomputable def ec82752_1634_1_676 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_18

@[reducible] noncomputable def ec82752_1634_1_680 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_279

@[reducible] noncomputable def ec82752_1634_1_682 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_276

@[reducible] noncomputable def ec82752_1634_1_684 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_18

@[reducible] noncomputable def ec82752_1634_1_685 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec82752_1634_1_656

@[reducible] noncomputable def ec82752_1634_1_686 :
    Nat :=
  Nat.mul (nat_lit 70) ec82752_1634_1_656

@[reducible] noncomputable def ec82752_1634_1_688 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_276

theorem ec82752_1634_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_622 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_622 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_1634_1_622 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_1634_1_622 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_622 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_622 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_1634_1_622 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_1634_1_622 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_622 P) → @LE.le.{0} Real Real.instLE (ec82752_1634_1_622 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec82752_1634_1_692 :
    Nat :=
  ec82752_1634_1_14 ec82752_1634_1_648

theorem ec82752_1634_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec82752_1634_1_590 P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec82752_1634_1_590 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec82752_1634_1_590 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_106 (nat_lit 2) (ec82752_1634_1_590 P)

theorem ec82752_1634_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_633 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_633 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_1634_1_633 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_1634_1_633 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_633 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_633 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_1634_1_633 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_1634_1_633 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_633 P) → @LE.le.{0} Real Real.instLE (ec82752_1634_1_633 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec82752_1634_1_698 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_81

@[reducible] noncomputable def ec82752_1634_1_702 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_331

@[reducible] noncomputable def ec82752_1634_1_706 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_331

@[reducible] noncomputable def ec82752_1634_1_709 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_336

@[reducible] noncomputable def ec82752_1634_1_713 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_81

@[reducible] noncomputable def ec82752_1634_1_714 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_336

@[reducible] noncomputable def ec82752_1634_1_715 :
    Nat :=
  ec82752_1634_1_55 ec82752_1634_1_664

@[reducible] noncomputable def ec82752_1634_1_717 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1162623955189365655201959116729)) ec82752_1634_1_665

@[reducible] noncomputable def ec82752_1634_1_723 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_379

@[reducible] noncomputable def ec82752_1634_1_725 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_698

@[reducible] noncomputable def ec82752_1634_1_727 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_384

@[reducible] noncomputable def ec82752_1634_1_728 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_379

@[reducible] noncomputable def ec82752_1634_1_731 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_142

@[reducible] noncomputable def ec82752_1634_1_732 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_142

@[reducible] noncomputable def ec82752_1634_1_734 :
    Nat :=
  Nat.mul (nat_lit 1) ec82752_1634_1_713

@[reducible] noncomputable def ec82752_1634_1_736 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_384

theorem ec82752_1634_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604 ec82752_1634_1_130 ec82752_1634_1_604 :=
  ec82752_1634_1_243 ec82752_1634_1_604

theorem ec82752_1634_1_742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_130 d) :=
  ec82752_1634_1_226 ec82752_1634_1_604

theorem ec82752_1634_1_746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_130 d) :=
  ec82752_1634_1_202 ec82752_1634_1_604

theorem ec82752_1634_1_747 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604 d t :=
  ec82752_1634_1_221 ec82752_1634_1_604

@[reducible] noncomputable def ec82752_1634_1_749 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_414

@[reducible] noncomputable def ec82752_1634_1_752 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_415

@[reducible] noncomputable def ec82752_1634_1_754 :
    Nat :=
  Nat.mul (nat_lit 383) ec82752_1634_1_728

theorem ec82752_1634_1_755 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_740

@[reducible] noncomputable def ec82752_1634_1_762 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_245

@[reducible] noncomputable def ec82752_1634_1_763 :
    Nat :=
  Nat.mul (nat_lit 380) ec82752_1634_1_723

theorem ec82752_1634_1_765 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_740 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_740 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_740

@[reducible] noncomputable def ec82752_1634_1_766 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_414

@[reducible] noncomputable def ec82752_1634_1_768 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_245

theorem ec82752_1634_1_770 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_740 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_740

@[reducible] noncomputable def ec82752_1634_1_772 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_415

@[reducible] noncomputable def ec82752_1634_1_782 :
    Nat :=
  Nat.mul (nat_lit 385) ec82752_1634_1_766

@[reducible] noncomputable def ec82752_1634_1_783 :
    Nat :=
  Nat.mul (nat_lit 65536) ec82752_1634_1_762

@[reducible] noncomputable def ec82752_1634_1_784 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_302

@[reducible] noncomputable def ec82752_1634_1_785 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_427

@[reducible] noncomputable def ec82752_1634_1_786 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_443

@[reducible] noncomputable def ec82752_1634_1_789 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_443

@[reducible] noncomputable def ec82752_1634_1_792 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_302

@[reducible] noncomputable def ec82752_1634_1_795 :
    Nat :=
  Nat.mul (nat_lit 380) ec82752_1634_1_749

@[reducible] noncomputable def ec82752_1634_1_801 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_427

theorem ec82752_1634_1_803 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711 ec82752_1634_1_98 ec82752_1634_1_711 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711

theorem ec82752_1634_1_806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_148 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_211 (ec82752_1634_1_673 P)

theorem ec82752_1634_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_232 (ec82752_1634_1_673 P)

theorem ec82752_1634_1_809 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711

theorem ec82752_1634_1_811 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711

theorem ec82752_1634_1_815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P) ec82752_1634_1_148 (ec82752_1634_1_673 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_214 (ec82752_1634_1_673 P)

theorem ec82752_1634_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_148 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_209 (ec82752_1634_1_673 P)

@[reducible] noncomputable def ec82752_1634_1_821 :
    Nat :=
  ec82752_1634_1_500 ec82752_1634_1_464

theorem ec82752_1634_1_823 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_812 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_812 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_812

theorem ec82752_1634_1_825 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_812 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_812 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_812

@[reducible] noncomputable def ec82752_1634_1_828 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_346

theorem ec82752_1634_1_831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_810 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_810 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_810 P)

@[reducible] noncomputable def ec82752_1634_1_834 :
    Nat :=
  ec82752_1634_1_496 ec82752_1634_1_464

@[reducible] noncomputable def ec82752_1634_1_835 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_346

theorem ec82752_1634_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_810 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_810 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_810 P)

@[reducible] noncomputable def ec82752_1634_1_840 :
    Nat :=
  ec82752_1634_1_501 ec82752_1634_1_459

@[reducible] noncomputable def ec82752_1634_1_841 :
    Nat :=
  ec82752_1634_1_497 ec82752_1634_1_459

@[reducible] noncomputable def ec82752_1634_1_844 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_390

@[reducible] noncomputable def ec82752_1634_1_848 :
    Nat :=
  Nat.add ec82752_1634_1_343 ec82752_1634_1_644

@[reducible] noncomputable def ec82752_1634_1_849 :
    Nat :=
  Nat.add ec82752_1634_1_608 ec82752_1634_1_383

@[reducible] noncomputable def ec82752_1634_1_858 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_390

theorem ec82752_1634_1_861 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758 ec82752_1634_1_104 ec82752_1634_1_758 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758

theorem ec82752_1634_1_862 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758

theorem ec82752_1634_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758

@[reducible] noncomputable def ec82752_1634_1_870 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_405

@[reducible] noncomputable def ec82752_1634_1_871 :
    Nat :=
  Nat.mul (nat_lit 383) ec82752_1634_1_858

@[reducible] noncomputable def ec82752_1634_1_876 :
    Nat :=
  Nat.mul (nat_lit 3) ec82752_1634_1_858

@[reducible] noncomputable def ec82752_1634_1_878 :
    Nat :=
  Nat.mul (nat_lit 10000) ec82752_1634_1_844

@[reducible] noncomputable def ec82752_1634_1_879 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_405

@[reducible] noncomputable def ec82752_1634_1_883 :
    Nat :=
  ec82752_1634_1_40 ec82752_1634_1_848

@[reducible] noncomputable def ec82752_1634_1_886 :
    Nat :=
  ec82752_1634_1_32 ec82752_1634_1_849

@[reducible] noncomputable def ec82752_1634_1_887 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_431

@[reducible] noncomputable def ec82752_1634_1_889 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_431

@[reducible] noncomputable def ec82752_1634_1_899 :
    Nat :=
  Nat.add ec82752_1634_1_692 ec82752_1634_1_400

@[reducible] noncomputable def ec82752_1634_1_900 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_469

@[reducible] noncomputable def ec82752_1634_1_901 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_469

@[reducible] noncomputable def ec82752_1634_1_904 :
    Nat :=
  ec82752_1634_1_436 ec82752_1634_1_662

@[reducible] noncomputable def ec82752_1634_1_911 :
    Nat :=
  Nat.add ec82752_1634_1_520 ec82752_1634_1_545

@[reducible] noncomputable def ec82752_1634_1_913 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_476

theorem ec82752_1634_1_916 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_233 d) :=
  ec82752_1634_1_273 ec82752_1634_1_816

theorem ec82752_1634_1_920 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 ec82752_1634_1_233 ec82752_1634_1_816 :=
  ec82752_1634_1_264 ec82752_1634_1_816

theorem ec82752_1634_1_921 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_233 d) :=
  ec82752_1634_1_303 ec82752_1634_1_816

theorem ec82752_1634_1_923 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 d t :=
  ec82752_1634_1_288 ec82752_1634_1_816

@[reducible] noncomputable def ec82752_1634_1_924 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_476

theorem ec82752_1634_1_928 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_918 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_918 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_918

@[reducible] noncomputable def ec82752_1634_1_929 :
    Nat :=
  Nat.add ec82752_1634_1_531 ec82752_1634_1_548

theorem ec82752_1634_1_931 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_918 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_918

theorem ec82752_1634_1_933 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_918 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_918 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_918 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_918

theorem ec82752_1634_1_936 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_918

theorem ec82752_1634_1_938 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_918

theorem ec82752_1634_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec82752_1634_1_452 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec82752_1634_1_452 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec82752_1634_1_312 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec82752_1634_1_185 Bool.false (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 380))))

@[reducible] noncomputable def ec82752_1634_1_944 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_515

theorem ec82752_1634_1_945 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_137 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868

theorem ec82752_1634_1_947 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_137 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868

theorem ec82752_1634_1_949 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868

theorem ec82752_1634_1_953 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_147 d) :=
  ec82752_1634_1_238 ec82752_1634_1_865

theorem ec82752_1634_1_954 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 ec82752_1634_1_137 ec82752_1634_1_868 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868

@[reducible] noncomputable def ec82752_1634_1_956 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_515

theorem ec82752_1634_1_958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_147 d) :=
  ec82752_1634_1_235 ec82752_1634_1_865

theorem ec82752_1634_1_959 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865 ec82752_1634_1_147 ec82752_1634_1_865 :=
  ec82752_1634_1_203 ec82752_1634_1_865

theorem ec82752_1634_1_960 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865 d t :=
  ec82752_1634_1_219 ec82752_1634_1_865

theorem ec82752_1634_1_963 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_948 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_948 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_948

theorem ec82752_1634_1_965 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_940 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_940 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_940

theorem ec82752_1634_1_967 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_948 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_948 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_948

theorem ec82752_1634_1_968 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_940 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_940 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_940

theorem ec82752_1634_1_970 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_940 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_940 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_940

theorem ec82752_1634_1_971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P)

@[reducible] noncomputable def ec82752_1634_1_976 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_537

theorem ec82752_1634_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) ec82752_1634_1_143 (ec82752_1634_1_884 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P)

theorem ec82752_1634_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_143 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P)

@[reducible] noncomputable def ec82752_1634_1_979 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_537

theorem ec82752_1634_1_980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_143 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P)

theorem ec82752_1634_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_974 P)

theorem ec82752_1634_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_974 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_974 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_974 P)

theorem ec82752_1634_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_974 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_974 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_974 P)

@[reducible] noncomputable def ec82752_1634_1_984 :
    Nat :=
  ec82752_1634_1_623 ec82752_1634_1_574

theorem ec82752_1634_1_986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec82752_1634_1_547 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec82752_1634_1_547 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec82752_1634_1_435 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))

@[reducible] noncomputable def ec82752_1634_1_987 :
    Nat :=
  Nat.add ec82752_1634_1_646 ec82752_1634_1_539

@[reducible] noncomputable def ec82752_1634_1_990 :
    Nat :=
  ec82752_1634_1_631 ec82752_1634_1_574

theorem ec82752_1634_1_997 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_148 d) :=
  ec82752_1634_1_209 ec82752_1634_1_909

@[reducible] noncomputable def ec82752_1634_1_1000 :
    Nat :=
  Nat.add ec82752_1634_1_560 ec82752_1634_1_649

theorem ec82752_1634_1_1001 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909 ec82752_1634_1_148 ec82752_1634_1_909 :=
  ec82752_1634_1_214 ec82752_1634_1_909

theorem ec82752_1634_1_1002 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909 d t :=
  ec82752_1634_1_232 ec82752_1634_1_909

theorem ec82752_1634_1_1003 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_148 d) :=
  ec82752_1634_1_211 ec82752_1634_1_909

theorem ec82752_1634_1_1006 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910 ec82752_1634_1_148 ec82752_1634_1_910 :=
  ec82752_1634_1_214 ec82752_1634_1_910

theorem ec82752_1634_1_1008 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_994

theorem ec82752_1634_1_1009 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_994 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_994

@[reducible] noncomputable def ec82752_1634_1_1011 :
    Nat :=
  Nat.add ec82752_1634_1_680 ec82752_1634_1_578

@[reducible] noncomputable def ec82752_1634_1_1012 :
    Nat :=
  Nat.add ec82752_1634_1_532 ec82752_1634_1_702

@[reducible] noncomputable def ec82752_1634_1_1013 :
    Nat :=
  Nat.add ec82752_1634_1_674 ec82752_1634_1_561

theorem ec82752_1634_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_148 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_211 (ec82752_1634_1_961 P)

theorem ec82752_1634_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_148 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_209 (ec82752_1634_1_961 P)

theorem ec82752_1634_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_232 (ec82752_1634_1_961 P)

theorem ec82752_1634_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P) ec82752_1634_1_148 (ec82752_1634_1_961 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_214 (ec82752_1634_1_961 P)

theorem ec82752_1634_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1015 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1015 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1015 P)

@[reducible] noncomputable def ec82752_1634_1_1026 :
    Nat :=
  Nat.add ec82752_1634_1_595 ec82752_1634_1_688

theorem ec82752_1634_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1015 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1015 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1015 P)

@[reducible] noncomputable def ec82752_1634_1_1029 :
    Nat :=
  ec82752_1634_1_12 ec82752_1634_1_1012

@[reducible] noncomputable def ec82752_1634_1_1030 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1011

@[reducible] noncomputable def ec82752_1634_1_1035 :
    Nat :=
  Nat.add ec82752_1634_1_556 ec82752_1634_1_736

@[reducible] noncomputable def ec82752_1634_1_1036 :
    Nat :=
  Nat.add ec82752_1634_1_709 ec82752_1634_1_613

@[reducible] noncomputable def ec82752_1634_1_1037 :
    Nat :=
  Nat.add ec82752_1634_1_507 ec82752_1634_1_782

@[reducible] noncomputable def ec82752_1634_1_1042 :
    Nat :=
  Nat.add ec82752_1634_1_821 ec82752_1634_1_519

@[reducible] noncomputable def ec82752_1634_1_1043 :
    Nat :=
  Nat.add ec82752_1634_1_684 ec82752_1634_1_685

@[reducible] noncomputable def ec82752_1634_1_1045 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1036

@[reducible] noncomputable def ec82752_1634_1_1046 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1037

@[reducible] noncomputable def ec82752_1634_1_1047 :
    Nat :=
  ec82752_1634_1_48 ec82752_1634_1_1035

@[reducible] noncomputable def ec82752_1634_1_1052 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1042

theorem ec82752_1634_1_1054 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_124) ec82752_1634_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec82752_1634_1_124)) (Nat.mul n ec82752_1634_1_361) :=
  ec82752_1634_1_938 ec82752_1634_1_124 ec82752_1634_1_361

@[reducible] noncomputable def ec82752_1634_1_1055 :
    Nat :=
  Nat.add ec82752_1634_1_725 ec82752_1634_1_686

@[reducible] noncomputable def ec82752_1634_1_1057 :
    Nat :=
  Nat.add ec82752_1634_1_786 ec82752_1634_1_651

@[reducible] noncomputable def ec82752_1634_1_1059 :
    Nat :=
  Nat.add ec82752_1634_1_706 ec82752_1634_1_723

@[reducible] noncomputable def ec82752_1634_1_1060 :
    Nat :=
  Nat.add ec82752_1634_1_763 ec82752_1634_1_670

@[reducible] noncomputable def ec82752_1634_1_1063 :
    Nat :=
  Nat.add ec82752_1634_1_671 ec82752_1634_1_792

@[reducible] noncomputable def ec82752_1634_1_1066 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1060

@[reducible] noncomputable def ec82752_1634_1_1067 :
    Nat :=
  ec82752_1634_1_12 ec82752_1634_1_1059

@[reducible] noncomputable def ec82752_1634_1_1069 :
    Nat :=
  Nat.add ec82752_1634_1_795 ec82752_1634_1_714

@[reducible] noncomputable def ec82752_1634_1_1070 :
    Nat :=
  Nat.add ec82752_1634_1_834 ec82752_1634_1_682

@[reducible] noncomputable def ec82752_1634_1_1071 :
    Nat :=
  Nat.add ec82752_1634_1_727 ec82752_1634_1_749

@[reducible] noncomputable def ec82752_1634_1_1073 :
    Nat :=
  ec82752_1634_1_27 ec82752_1634_1_1063

@[reducible] noncomputable def ec82752_1634_1_1074 :
    Nat :=
  Nat.add ec82752_1634_1_883 ec82752_1634_1_601

@[reducible] noncomputable def ec82752_1634_1_1076 :
    Nat :=
  Nat.add ec82752_1634_1_625 ec82752_1634_1_886

@[reducible] noncomputable def ec82752_1634_1_1080 :
    Nat :=
  ec82752_1634_1_48 ec82752_1634_1_1071

@[reducible] noncomputable def ec82752_1634_1_1081 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1069

@[reducible] noncomputable def ec82752_1634_1_1082 :
    Nat :=
  Nat.add ec82752_1634_1_835 ec82752_1634_1_732

@[reducible] noncomputable def ec82752_1634_1_1092 :
    Nat :=
  Nat.add ec82752_1634_1_841 ec82752_1634_1_754

theorem ec82752_1634_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) ec82752_1634_1_528 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.mul (Nat.succ (nat_lit 299)) ec82752_1634_1_528) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_981 P ec82752_1634_1_528 Bool.true (nat_lit 299)

@[reducible] noncomputable def ec82752_1634_1_1095 :
    Nat :=
  Nat.add ec82752_1634_1_789 ec82752_1634_1_840

theorem ec82752_1634_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec82752_1634_1_596 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec82752_1634_1_596 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec82752_1634_1_474 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec82752_1634_1_439 Bool.false (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 385))))

theorem ec82752_1634_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec82752_1634_1_611 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 383) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec82752_1634_1_611 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 383) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec82752_1634_1_472 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 383) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec82752_1634_1_438 Bool.false (nat_lit 383) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 383))))

@[reducible] noncomputable def ec82752_1634_1_1103 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1092

@[reducible] noncomputable def ec82752_1634_1_1104 :
    Nat :=
  Nat.add ec82752_1634_1_887 ec82752_1634_1_731

@[reducible] noncomputable def ec82752_1634_1_1106 :
    Nat :=
  Nat.add ec82752_1634_1_784 ec82752_1634_1_858

@[reducible] noncomputable def ec82752_1634_1_1107 :
    Nat :=
  Nat.add ec82752_1634_1_1000 ec82752_1634_1_533

@[reducible] noncomputable def ec82752_1634_1_1112 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1095

@[reducible] noncomputable def ec82752_1634_1_1113 :
    Nat :=
  Nat.add ec82752_1634_1_586 ec82752_1634_1_987

theorem ec82752_1634_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_204 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_299 (ec82752_1634_1_1078 P)

theorem ec82752_1634_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) ec82752_1634_1_204 (ec82752_1634_1_1078 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_292 (ec82752_1634_1_1078 P)

theorem ec82752_1634_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_204 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_280 (ec82752_1634_1_1078 P)

@[reducible] noncomputable def ec82752_1634_1_1122 :
    Nat :=
  ec82752_1634_1_42 ec82752_1634_1_1104

@[reducible] noncomputable def ec82752_1634_1_1123 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1107

theorem ec82752_1634_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_262 (ec82752_1634_1_1078 P)

theorem ec82752_1634_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) ec82752_1634_1_204 (ec82752_1634_1_1075 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_292 (ec82752_1634_1_1075 P)

@[reducible] noncomputable def ec82752_1634_1_1131 :
    Nat :=
  ec82752_1634_1_27 ec82752_1634_1_1106

@[reducible] noncomputable def ec82752_1634_1_1134 :
    Nat :=
  Nat.add ec82752_1634_1_913 ec82752_1634_1_734

theorem ec82752_1634_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1116 P)

@[reducible] noncomputable def ec82752_1634_1_1138 :
    Nat :=
  Nat.add ec82752_1634_1_870 ec82752_1634_1_828

theorem ec82752_1634_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1116 P)

theorem ec82752_1634_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1116 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1116 P)

theorem ec82752_1634_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1116 P)

theorem ec82752_1634_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1116 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1116 P)

@[reducible] noncomputable def ec82752_1634_1_1152 :
    Nat :=
  Nat.add ec82752_1634_1_676 ec82752_1634_1_990

@[reducible] noncomputable def ec82752_1634_1_1153 :
    Nat :=
  Nat.add ec82752_1634_1_1026 ec82752_1634_1_575

@[reducible] noncomputable def ec82752_1634_1_1154 :
    Nat :=
  Nat.add ec82752_1634_1_626 ec82752_1634_1_1013

@[reducible] noncomputable def ec82752_1634_1_1155 :
    Nat :=
  ec82752_1634_1_42 ec82752_1634_1_1138

@[reducible] noncomputable def ec82752_1634_1_1160 :
    Nat :=
  Nat.add ec82752_1634_1_871 ec82752_1634_1_879

@[reducible] noncomputable def ec82752_1634_1_1162 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1152

@[reducible] noncomputable def ec82752_1634_1_1165 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1153

@[reducible] noncomputable def ec82752_1634_1_1168 :
    Nat :=
  ec82752_1634_1_42 ec82752_1634_1_1160

@[reducible] noncomputable def ec82752_1634_1_1170 :
    Nat :=
  Nat.add ec82752_1634_1_878 ec82752_1634_1_900

@[reducible] noncomputable def ec82752_1634_1_1173 :
    Nat :=
  Nat.add ec82752_1634_1_901 ec82752_1634_1_889

@[reducible] noncomputable def ec82752_1634_1_1176 :
    Nat :=
  ec82752_1634_1_42 ec82752_1634_1_1170

@[reducible] noncomputable def ec82752_1634_1_1179 :
    Nat :=
  ec82752_1634_1_42 ec82752_1634_1_1173

@[reducible] noncomputable def ec82752_1634_1_1181 :
    Nat :=
  Nat.add ec82752_1634_1_979 ec82752_1634_1_876

theorem ec82752_1634_1_1183 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604 ec82752_1634_1_87 ec82752_1634_1_448 :=
  ec82752_1634_1_747 ec82752_1634_1_87 ec82752_1634_1_72 ec82752_1634_1_448 ec82752_1634_1_738

@[reducible] noncomputable def ec82752_1634_1_1185 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1181

@[reducible] noncomputable def ec82752_1634_1_1188 :
    Nat :=
  Nat.add ec82752_1634_1_924 ec82752_1634_1_956

@[reducible] noncomputable def ec82752_1634_1_1190 :
    Nat :=
  Nat.add ec82752_1634_1_783 ec82752_1634_1_1043

@[reducible] noncomputable def ec82752_1634_1_1193 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1188

@[reducible] noncomputable def ec82752_1634_1_1197 :
    Nat :=
  Nat.add ec82752_1634_1_944 ec82752_1634_1_976

@[reducible] noncomputable def ec82752_1634_1_1199 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1190

@[reducible] noncomputable def ec82752_1634_1_1201 :
    Nat :=
  Nat.add ec82752_1634_1_772 ec82752_1634_1_1057

@[reducible] noncomputable def ec82752_1634_1_1203 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1197

theorem ec82752_1634_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P) ec82752_1634_1_79 (ec82752_1634_1_492 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_807 P ec82752_1634_1_79 (ec82752_1634_1_99 P) (ec82752_1634_1_492 P) (ec82752_1634_1_815 P)

theorem ec82752_1634_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) ec82752_1634_1_589 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) ec82752_1634_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_589 ec82752_1634_1_587) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_974 P) ec82752_1634_1_589 ec82752_1634_1_587 Bool.true Bool.false

theorem ec82752_1634_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) ec82752_1634_1_520 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) ec82752_1634_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1015 P) ec82752_1634_1_520 ec82752_1634_1_545 Bool.true Bool.false

@[reducible] noncomputable def ec82752_1634_1_1210 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1201

theorem ec82752_1634_1_1213 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711 ec82752_1634_1_53 ec82752_1634_1_310 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711 ec82752_1634_1_53 ec82752_1634_1_456 ec82752_1634_1_310 ec82752_1634_1_803

@[reducible] noncomputable def ec82752_1634_1_1214 :
    Nat :=
  Nat.add ec82752_1634_1_801 ec82752_1634_1_1070

@[reducible] noncomputable def ec82752_1634_1_1216 :
    Nat :=
  Nat.add ec82752_1634_1_1082 ec82752_1634_1_768

@[reducible] noncomputable def ec82752_1634_1_1218 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1214

@[reducible] noncomputable def ec82752_1634_1_1219 :
    Nat :=
  ec82752_1634_1_42 ec82752_1634_1_1216

theorem ec82752_1634_1_1226 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758 ec82752_1634_1_31 ec82752_1634_1_311 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758 ec82752_1634_1_31 ec82752_1634_1_503 ec82752_1634_1_311 ec82752_1634_1_861

@[reducible] noncomputable def ec82752_1634_1_1230 :
    Nat :=
  Nat.add ec82752_1634_1_1052 ec82752_1634_1_1046

@[reducible] noncomputable def ec82752_1634_1_1231 :
    Nat :=
  Nat.add ec82752_1634_1_1030 ec82752_1634_1_1066

theorem ec82752_1634_1_1234 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 ec82752_1634_1_157 ec82752_1634_1_610 :=
  ec82752_1634_1_923 ec82752_1634_1_157 ec82752_1634_1_69 ec82752_1634_1_610 ec82752_1634_1_920

@[reducible] noncomputable def ec82752_1634_1_1237 :
    Nat :=
  Nat.add ec82752_1634_1_1193 ec82752_1634_1_717

@[reducible] noncomputable def ec82752_1634_1_1241 :
    Nat :=
  Nat.add ec82752_1634_1_1045 ec82752_1634_1_1081

@[reducible] noncomputable def ec82752_1634_1_1242 :
    Nat :=
  Nat.add ec82752_1634_1_984 ec82752_1634_1_1134

@[reducible] noncomputable def ec82752_1634_1_1246 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1242

theorem ec82752_1634_1_1247 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 ec82752_1634_1_93 ec82752_1634_1_704 :=
  ec82752_1634_1_949 ec82752_1634_1_93 ec82752_1634_1_69 ec82752_1634_1_704 ec82752_1634_1_954

theorem ec82752_1634_1_1249 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865 ec82752_1634_1_101 ec82752_1634_1_449 :=
  ec82752_1634_1_960 ec82752_1634_1_101 ec82752_1634_1_456 ec82752_1634_1_449 ec82752_1634_1_959

theorem ec82752_1634_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) ec82752_1634_1_78 (ec82752_1634_1_718 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_971 P ec82752_1634_1_78 (ec82752_1634_1_99 P) (ec82752_1634_1_718 P) (ec82752_1634_1_977 P)

theorem ec82752_1634_1_1253 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_604 ec82752_1634_1_30 ec82752_1634_1_213 :=
  ec82752_1634_1_747 ec82752_1634_1_30 ec82752_1634_1_124 ec82752_1634_1_213 ec82752_1634_1_1183

@[reducible] noncomputable def ec82752_1634_1_1256 :
    Nat :=
  Nat.add ec82752_1634_1_1055 ec82752_1634_1_1131

theorem ec82752_1634_1_1262 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909 ec82752_1634_1_79 ec82752_1634_1_780 :=
  ec82752_1634_1_1002 ec82752_1634_1_79 ec82752_1634_1_66 ec82752_1634_1_780 ec82752_1634_1_1001

@[reducible] noncomputable def ec82752_1634_1_1265 :
    Nat :=
  Nat.add ec82752_1634_1_1112 ec82752_1634_1_1103

theorem ec82752_1634_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_673 P) ec82752_1634_1_46 ec82752_1634_1_290 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_807 P ec82752_1634_1_46 (ec82752_1634_1_131 P) ec82752_1634_1_290 (ec82752_1634_1_1205 P)

theorem ec82752_1634_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P) ec82752_1634_1_79 ec82752_1634_1_780 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1018 P ec82752_1634_1_79 (ec82752_1634_1_131 P) ec82752_1634_1_780 (ec82752_1634_1_1021 P)

@[reducible] noncomputable def ec82752_1634_1_1275 :
    Nat :=
  Nat.add ec82752_1634_1_1210 ec82752_1634_1_1029

@[reducible] noncomputable def ec82752_1634_1_1277 :
    Nat :=
  Nat.add ec82752_1634_1_1168 ec82752_1634_1_1122

@[reducible] noncomputable def ec82752_1634_1_1280 :
    Nat :=
  Nat.add ec82752_1634_1_1218 ec82752_1634_1_1047

@[reducible] noncomputable def ec82752_1634_1_1286 :
    Nat :=
  Nat.add ec82752_1634_1_1162 ec82752_1634_1_1176

@[reducible] noncomputable def ec82752_1634_1_1289 :
    Nat :=
  Nat.add ec82752_1634_1_1185 ec82752_1634_1_1155

@[reducible] noncomputable def ec82752_1634_1_1294 :
    Nat :=
  Nat.add ec82752_1634_1_1179 ec82752_1634_1_1203

@[reducible] noncomputable def ec82752_1634_1_1296 :
    Nat :=
  Nat.add ec82752_1634_1_1067 ec82752_1634_1_1231

theorem ec82752_1634_1_1299 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_865 ec82752_1634_1_23 ec82752_1634_1_309 :=
  ec82752_1634_1_960 ec82752_1634_1_23 ec82752_1634_1_72 ec82752_1634_1_309 ec82752_1634_1_1249

theorem ec82752_1634_1_1300 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 ec82752_1634_1_84 ec82752_1634_1_454 :=
  ec82752_1634_1_923 ec82752_1634_1_84 ec82752_1634_1_66 ec82752_1634_1_454 ec82752_1634_1_1234

@[reducible] noncomputable def ec82752_1634_1_1304 :
    Nat :=
  Nat.add ec82752_1634_1_1080 ec82752_1634_1_1241

@[reducible] noncomputable def ec82752_1634_1_1305 :
    Nat :=
  Nat.add ec82752_1634_1_1073 ec82752_1634_1_1246

@[reducible] noncomputable def ec82752_1634_1_1307 :
    Nat :=
  Nat.add ec82752_1634_1_1219 ec82752_1634_1_1199

theorem ec82752_1634_1_1309 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 ec82752_1634_1_41 ec82752_1634_1_260 :=
  ec82752_1634_1_949 ec82752_1634_1_41 ec82752_1634_1_456 ec82752_1634_1_260 ec82752_1634_1_1247

theorem ec82752_1634_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) ec82752_1634_1_52 ec82752_1634_1_275 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_971 P ec82752_1634_1_52 (ec82752_1634_1_471 P) ec82752_1634_1_275 (ec82752_1634_1_1251 P)

theorem ec82752_1634_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) ec82752_1634_1_155 ec82752_1634_1_895 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1125 P ec82752_1634_1_155 (ec82752_1634_1_471 P) ec82752_1634_1_895 (ec82752_1634_1_1119 P)

theorem ec82752_1634_1_1322 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_909 ec82752_1634_1_46 ec82752_1634_1_290 :=
  ec82752_1634_1_1002 ec82752_1634_1_46 ec82752_1634_1_524 ec82752_1634_1_290 ec82752_1634_1_1262

@[reducible] noncomputable def ec82752_1634_1_1323 :
    Nat :=
  Nat.add ec82752_1634_1_1123 ec82752_1634_1_1275

theorem ec82752_1634_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P) ec82752_1634_1_46 ec82752_1634_1_290 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1018 P ec82752_1634_1_46 ec82752_1634_1_524 ec82752_1634_1_290 (ec82752_1634_1_1272 P)

@[reducible] noncomputable def ec82752_1634_1_1328 :
    Nat :=
  Nat.add ec82752_1634_1_1165 ec82752_1634_1_1280

theorem ec82752_1634_1_1331 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816 ec82752_1634_1_25 ec82752_1634_1_201 :=
  ec82752_1634_1_923 ec82752_1634_1_25 ec82752_1634_1_124 ec82752_1634_1_201 ec82752_1634_1_1300

theorem ec82752_1634_1_1332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_816) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_233 ec82752_1634_1_25) :=
  ec82752_1634_1_916 ec82752_1634_1_25 ec82752_1634_1_124 ec82752_1634_1_201 ec82752_1634_1_1300

@[reducible] noncomputable def ec82752_1634_1_1336 :
    Nat :=
  Nat.add ec82752_1634_1_1113 ec82752_1634_1_1296

@[reducible] noncomputable def ec82752_1634_1_1338 :
    Nat :=
  Nat.add ec82752_1634_1_1237 ec82752_1634_1_1256

theorem ec82752_1634_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)

theorem ec82752_1634_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1342 P)

theorem ec82752_1634_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1342 P)

@[reducible] noncomputable def ec82752_1634_1_1352 :
    Nat :=
  Nat.add ec82752_1634_1_1154 ec82752_1634_1_1304

theorem ec82752_1634_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225731048600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225731048600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225731048600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)

theorem ec82752_1634_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_489 (ec82752_1634_1_1360 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)

theorem ec82752_1634_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_489 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)

theorem ec82752_1634_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)

theorem ec82752_1634_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225731048600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225731048600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225731048600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_482 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)

theorem ec82752_1634_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_482 (ec82752_1634_1_1359 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)

theorem ec82752_1634_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225731048600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225731048600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225731048600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_482 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)

theorem ec82752_1634_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_489 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)

theorem ec82752_1634_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1365 P)

theorem ec82752_1634_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_1634_1_1365 P)

theorem ec82752_1634_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1365 P)

theorem ec82752_1634_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1365 P)

theorem ec82752_1634_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_1365 P)

theorem ec82752_1634_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1365 P)

theorem ec82752_1634_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1369 P)

theorem ec82752_1634_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1365 P)

theorem ec82752_1634_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1365 P)

@[reducible] noncomputable def ec82752_1634_1_1390 :
    Nat :=
  Nat.add ec82752_1634_1_1289 ec82752_1634_1_1277

theorem ec82752_1634_1_1391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) ec82752_1634_1_110 ec82752_1634_1_494 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1125 P ec82752_1634_1_110 ec82752_1634_1_456 ec82752_1634_1_494 (ec82752_1634_1_1317 P)

@[reducible] noncomputable def ec82752_1634_1_1395 :
    Nat :=
  Nat.add ec82752_1634_1_1294 ec82752_1634_1_1286

@[reducible] noncomputable def ec82752_1634_1_1413 :
    Nat :=
  Nat.add ec82752_1634_1_1230 ec82752_1634_1_1328

@[reducible] noncomputable def ec82752_1634_1_1415 :
    Nat :=
  Nat.add ec82752_1634_1_1265 ec82752_1634_1_1323

theorem ec82752_1634_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_543 (ec82752_1634_1_1414 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)

theorem ec82752_1634_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13948586106639804443008369164288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13948586106639804443008369164288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13948586106639804443008369164288) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)

theorem ec82752_1634_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13948586106639804443008369164288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13948586106639804443008369164288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13948586106639804443008369164288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_543 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)

theorem ec82752_1634_1_1421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13948586106639804443008369164288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13948586106639804443008369164288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13948586106639804443008369164288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_543 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)

theorem ec82752_1634_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1420 P)

theorem ec82752_1634_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1420 P)

theorem ec82752_1634_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1420 P)

theorem ec82752_1634_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1420 P)

theorem ec82752_1634_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1420 P)

theorem ec82752_1634_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec82752_1634_1_1420 P)

theorem ec82752_1634_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1420 P)

theorem ec82752_1634_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_1420 P)

@[reducible] noncomputable def ec82752_1634_1_1430 :
    Nat :=
  Nat.add ec82752_1634_1_1307 ec82752_1634_1_1305

theorem ec82752_1634_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P) ec82752_1634_1_37 ec82752_1634_1_313 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1125 P ec82752_1634_1_37 ec82752_1634_1_175 ec82752_1634_1_313 (ec82752_1634_1_1391 P)

theorem ec82752_1634_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1078 P)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_204 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1118 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec82752_1634_1_1433 P)

theorem ec82752_1634_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4650495820757462621322661070000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4650495820757462621322661070000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4650495820757462621322661070000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)

theorem ec82752_1634_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4650495820757462621322661070000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4650495820757462621322661070000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4650495820757462621322661070000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)

theorem ec82752_1634_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)

theorem ec82752_1634_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4650495820757462621322661070000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4650495820757462621322661070000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4650495820757462621322661070000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)

theorem ec82752_1634_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.mul (Nat.succ (nat_lit 255)) ec82752_1634_1_526) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_981 P ec82752_1634_1_526 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_974 P) (ec82752_1634_1_132 P) (ec82752_1634_1_471 P) ec82752_1634_1_393 ec82752_1634_1_293 (ec82752_1634_1_983 P (ec82752_1634_1_99 P) ec82752_1634_1_337 (nat_lit 300) (ec82752_1634_1_978 P ec82752_1634_1_78 (ec82752_1634_1_99 P) (ec82752_1634_1_718 P) (ec82752_1634_1_977 P))) (ec82752_1634_1_980 P ec82752_1634_1_52 (ec82752_1634_1_471 P) ec82752_1634_1_275 (ec82752_1634_1_1251 P)) (ec82752_1634_1_373 P))

theorem ec82752_1634_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 (ec82752_1634_1_156 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_274 ec82752_1634_1_378) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_974 P) ec82752_1634_1_168 (ec82752_1634_1_156 P) ec82752_1634_1_274 ec82752_1634_1_378 (ec82752_1634_1_983 P ec82752_1634_1_124 ec82752_1634_1_208 (nat_lit 3519) (ec82752_1634_1_978 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec82752_1634_1_1315 P))) (ec82752_1634_1_982 P (ec82752_1634_1_99 P) ec82752_1634_1_345 (nat_lit 256) (ec82752_1634_1_980 P ec82752_1634_1_78 (ec82752_1634_1_99 P) (ec82752_1634_1_718 P) (ec82752_1634_1_977 P)))

@[reducible] noncomputable def ec82752_1634_1_1461 :
    Nat :=
  Nat.add ec82752_1634_1_1338 ec82752_1634_1_1395

theorem ec82752_1634_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_961 P)) ec82752_1634_1_911 Bool.true → @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 (ec82752_1634_1_210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_244 (ec82752_1634_1_961 P) ec82752_1634_1_911 ec82752_1634_1_168 (ec82752_1634_1_210 P) ec82752_1634_1_277 ec82752_1634_1_377 (ec82752_1634_1_1022 P ec82752_1634_1_124 ec82752_1634_1_234 (nat_lit 3519) (ec82752_1634_1_1017 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_1634_1_1326 P))) (ec82752_1634_1_1028 P (ec82752_1634_1_131 P) ec82752_1634_1_360 (nat_lit 256) (ec82752_1634_1_1014 P ec82752_1634_1_79 (ec82752_1634_1_131 P) ec82752_1634_1_780 (ec82752_1634_1_1021 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec82752_1634_1_1463 :
    Nat :=
  Nat.add ec82752_1634_1_1390 ec82752_1634_1_1430

theorem ec82752_1634_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P)) (Nat.add ec82752_1634_1_589 ec82752_1634_1_587) Bool.true → @LT.lt.{0} Real Real.instLT ec82752_1634_1_164 (ec82752_1634_1_499 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec82752_1634_1_143 (ec82752_1634_1_884 P) (Nat.add ec82752_1634_1_589 ec82752_1634_1_587) ec82752_1634_1_164 (ec82752_1634_1_499 P) (Nat.mul (nat_lit 263925) ec82752_1634_1_198) (Nat.mul (nat_lit 64) ec82752_1634_1_255) (ec82752_1634_1_982 P ec82752_1634_1_124 ec82752_1634_1_198 (nat_lit 263925) (ec82752_1634_1_980 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec82752_1634_1_1315 P))) (ec82752_1634_1_983 P (ec82752_1634_1_471 P) ec82752_1634_1_255 (nat_lit 64) (ec82752_1634_1_978 P ec82752_1634_1_52 (ec82752_1634_1_471 P) ec82752_1634_1_275 (ec82752_1634_1_1251 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true)

theorem ec82752_1634_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 ec82752_1634_1_566 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_256 ec82752_1634_1_351) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1015 P) ec82752_1634_1_168 ec82752_1634_1_566 ec82752_1634_1_256 ec82752_1634_1_351 (ec82752_1634_1_1028 P ec82752_1634_1_124 ec82752_1634_1_242 (nat_lit 3519) (ec82752_1634_1_1014 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_1634_1_1326 P))) (ec82752_1634_1_1022 P ec82752_1634_1_524 ec82752_1634_1_305 (nat_lit 256) (ec82752_1634_1_1017 P ec82752_1634_1_46 ec82752_1634_1_524 ec82752_1634_1_290 (ec82752_1634_1_1272 P)))

theorem ec82752_1634_1_1468 :
    @LT.lt.{0} Real Real.instLT ec82752_1634_1_488 ec82752_1634_1_178 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec82752_1634_1_98 ec82752_1634_1_711 (Nat.add ec82752_1634_1_282 ec82752_1634_1_231) ec82752_1634_1_488 ec82752_1634_1_178 (Nat.mul (nat_lit 10) ec82752_1634_1_192) (Nat.mul (nat_lit 7) ec82752_1634_1_146) (ec82752_1634_1_825 ec82752_1634_1_456 ec82752_1634_1_192 (nat_lit 10) (ec82752_1634_1_811 ec82752_1634_1_53 ec82752_1634_1_456 ec82752_1634_1_310 ec82752_1634_1_803)) (ec82752_1634_1_823 ec82752_1634_1_124 ec82752_1634_1_146 (nat_lit 7) (ec82752_1634_1_809 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec82752_1634_1_1213)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_812 ec82752_1634_1_477 ec82752_1634_1_189 ec82752_1634_1_282 ec82752_1634_1_231 (ec82752_1634_1_823 ec82752_1634_1_456 ec82752_1634_1_215 (nat_lit 100) (ec82752_1634_1_809 ec82752_1634_1_53 ec82752_1634_1_456 ec82752_1634_1_310 ec82752_1634_1_803)) (ec82752_1634_1_825 ec82752_1634_1_124 ec82752_1634_1_152 (nat_lit 70) (ec82752_1634_1_811 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec82752_1634_1_1213)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

theorem ec82752_1634_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_464 (ec82752_1634_1_1337 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_464 (ec82752_1634_1_660 P) (ec82752_1634_1_1337 P) (ec82752_1634_1_1363 P)

theorem ec82752_1634_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_459 (ec82752_1634_1_1339 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_459 (ec82752_1634_1_611 P) (ec82752_1634_1_1339 P) (ec82752_1634_1_1371 P)

theorem ec82752_1634_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_516 (ec82752_1634_1_1361 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_516 (ec82752_1634_1_660 P) (ec82752_1634_1_1361 P) (ec82752_1634_1_1417 P)

theorem ec82752_1634_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_427 (ec82752_1634_1_1314 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_427 (ec82752_1634_1_797 P) (ec82752_1634_1_1314 P) (ec82752_1634_1_1469 P)

theorem ec82752_1634_1_1480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_443 (ec82752_1634_1_1319 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_443 (ec82752_1634_1_659 P) (ec82752_1634_1_1319 P) (ec82752_1634_1_1470 P)

theorem ec82752_1634_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_574 (ec82752_1634_1_1437 P C f A j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_574 (ec82752_1634_1_818 P) (ec82752_1634_1_1437 P C f A j) (ec82752_1634_1_1445 P C f A j)

theorem ec82752_1634_1_1487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_487 (ec82752_1634_1_1335 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_487 (ec82752_1634_1_797 P) (ec82752_1634_1_1335 P) (ec82752_1634_1_1475 P)

theorem ec82752_1634_1_1488 :
    @LT.lt.{0} Real Real.instLT ec82752_1634_1_186 ec82752_1634_1_128 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec82752_1634_1_137 ec82752_1634_1_868 (Nat.add ec82752_1634_1_514 ec82752_1634_1_549) ec82752_1634_1_186 ec82752_1634_1_128 (Nat.mul (nat_lit 69) ec82752_1634_1_195) (Nat.mul (nat_lit 100) ec82752_1634_1_328) (ec82752_1634_1_963 ec82752_1634_1_124 ec82752_1634_1_195 (nat_lit 69) (ec82752_1634_1_945 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec82752_1634_1_1309)) (ec82752_1634_1_967 ec82752_1634_1_69 ec82752_1634_1_328 (nat_lit 100) (ec82752_1634_1_947 ec82752_1634_1_93 ec82752_1634_1_69 ec82752_1634_1_704 ec82752_1634_1_954)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_948 ec82752_1634_1_514 ec82752_1634_1_549 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_948 ec82752_1634_1_186 ec82752_1634_1_477 ec82752_1634_1_265 ec82752_1634_1_340 (ec82752_1634_1_967 ec82752_1634_1_124 ec82752_1634_1_218 (nat_lit 69) (ec82752_1634_1_947 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec82752_1634_1_1309)) (ec82752_1634_1_963 ec82752_1634_1_456 ec82752_1634_1_257 (nat_lit 100) (ec82752_1634_1_945 ec82752_1634_1_41 ec82752_1634_1_456 ec82752_1634_1_260 ec82752_1634_1_1247)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_948 ec82752_1634_1_521 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_948 ec82752_1634_1_456 ec82752_1634_1_69 ec82752_1634_1_263 ec82752_1634_1_339 (ec82752_1634_1_947 ec82752_1634_1_41 ec82752_1634_1_456 ec82752_1634_1_260 ec82752_1634_1_1247) (ec82752_1634_1_945 ec82752_1634_1_93 ec82752_1634_1_69 ec82752_1634_1_704 ec82752_1634_1_954) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

theorem ec82752_1634_1_1490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_489 ec82752_1634_1_414) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1364 P ec82752_1634_1_414 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1303 P) (ec82752_1634_1_1479 P)

theorem ec82752_1634_1_1491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_414 (ec82752_1634_1_1303 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_414 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1303 P) (ec82752_1634_1_1479 P)

theorem ec82752_1634_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_415 (ec82752_1634_1_1288 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_415 (ec82752_1634_1_788 P) (ec82752_1634_1_1288 P) (ec82752_1634_1_1480 P)

theorem ec82752_1634_1_1495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_465 (ec82752_1634_1_1327 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_465 (ec82752_1634_1_70 P) (ec82752_1634_1_1327 P) (ec82752_1634_1_1487 P)

theorem ec82752_1634_1_1496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_537 (ec82752_1634_1_1431 P C f A j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_537 (ec82752_1634_1_552 P) (ec82752_1634_1_1431 P C f A j) (ec82752_1634_1_1481 P C f A j)

theorem ec82752_1634_1_1497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_379 (ec82752_1634_1_1274 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_379 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1274 P) (ec82752_1634_1_1492 P)

theorem ec82752_1634_1_1498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_482 ec82752_1634_1_379) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1372 P ec82752_1634_1_379 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1274 P) (ec82752_1634_1_1492 P)

theorem ec82752_1634_1_1499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_384 (ec82752_1634_1_1283 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_384 (ec82752_1634_1_447 P) (ec82752_1634_1_1283 P) (ec82752_1634_1_1491 P)

theorem ec82752_1634_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_331 (ec82752_1634_1_1240 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_331 (ec82752_1634_1_447 P) (ec82752_1634_1_1240 P) (ec82752_1634_1_1497 P)

theorem ec82752_1634_1_1502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_336 (ec82752_1634_1_1255 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_336 (ec82752_1634_1_452 P) (ec82752_1634_1_1255 P) (ec82752_1634_1_1499 P)

theorem ec82752_1634_1_1503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_433 (ec82752_1634_1_1306 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_433 (ec82752_1634_1_547 P) (ec82752_1634_1_1306 P) (ec82752_1634_1_1495 P)

theorem ec82752_1634_1_1505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_279 (ec82752_1634_1_1211 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_279 (ec82752_1634_1_452 P) (ec82752_1634_1_1211 P) (ec82752_1634_1_1501 P)

theorem ec82752_1634_1_1506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_515 (ec82752_1634_1_1412 P C f A j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_515 (ec82752_1634_1_600 P) (ec82752_1634_1_1412 P C f A j) (ec82752_1634_1_1496 P C f A j)

theorem ec82752_1634_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_276 (ec82752_1634_1_1232 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_276 (ec82752_1634_1_70 P) (ec82752_1634_1_1232 P) (ec82752_1634_1_1502 P)

theorem ec82752_1634_1_1508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_407 (ec82752_1634_1_1276 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_407 (ec82752_1634_1_617 P) (ec82752_1634_1_1276 P) (ec82752_1634_1_1503 P)

theorem ec82752_1634_1_1509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_212 (ec82752_1634_1_1178 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_212 (ec82752_1634_1_70 P) (ec82752_1634_1_1178 P) (ec82752_1634_1_1505 P)

theorem ec82752_1634_1_1511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_194 (ec82752_1634_1_1198 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_194 ec82752_1634_1_456 (ec82752_1634_1_1198 P) (ec82752_1634_1_1507 P)

theorem ec82752_1634_1_1512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_386 (ec82752_1634_1_1258 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_386 (ec82752_1634_1_99 P) (ec82752_1634_1_1258 P) (ec82752_1634_1_1508 P)

theorem ec82752_1634_1_1513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_134 (ec82752_1634_1_1062 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_134 ec82752_1634_1_456 (ec82752_1634_1_1062 P) (ec82752_1634_1_1509 P)

theorem ec82752_1634_1_1514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_141 (ec82752_1634_1_1088 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_141 (ec82752_1634_1_483 P) (ec82752_1634_1_1088 P) (ec82752_1634_1_1511 P)

theorem ec82752_1634_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_476 (ec82752_1634_1_1370 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_476 (ec82752_1634_1_382 P C f A j) (ec82752_1634_1_1370 P) (ec82752_1634_1_1506 P C f A j)

theorem ec82752_1634_1_1517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_97 (ec82752_1634_1_866 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_97 (ec82752_1634_1_483 P) (ec82752_1634_1_866 P) (ec82752_1634_1_1513 P)

theorem ec82752_1634_1_1518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_363 (ec82752_1634_1_1227 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_363 (ec82752_1634_1_471 P) (ec82752_1634_1_1227 P) (ec82752_1634_1_1512 P)

theorem ec82752_1634_1_1519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_90 (ec82752_1634_1_851 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_90 (ec82752_1634_1_627 P) (ec82752_1634_1_851 P) (ec82752_1634_1_1514 P)

theorem ec82752_1634_1_1521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) ec82752_1634_1_29 ec82752_1634_1_300 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1362 P ec82752_1634_1_29 (ec82752_1634_1_627 P) ec82752_1634_1_300 (ec82752_1634_1_1517 P)

theorem ec82752_1634_1_1522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_489 ec82752_1634_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1364 P ec82752_1634_1_16 ec82752_1634_1_124 (ec82752_1634_1_693 P) (ec82752_1634_1_1519 P)

theorem ec82752_1634_1_1523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) ec82752_1634_1_16 (ec82752_1634_1_693 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1366 P ec82752_1634_1_16 ec82752_1634_1_124 (ec82752_1634_1_693 P) (ec82752_1634_1_1519 P)

theorem ec82752_1634_1_1524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_543 ec82752_1634_1_315) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1421 P ec82752_1634_1_315 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1207 P) (ec82752_1634_1_1518 P)

theorem ec82752_1634_1_1525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_315 (ec82752_1634_1_1207 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_315 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1207 P) (ec82752_1634_1_1518 P)

theorem ec82752_1634_1_1526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_469 (ec82752_1634_1_1355 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_469 (ec82752_1634_1_547 P) (ec82752_1634_1_1355 P) (ec82752_1634_1_1515 P C f A j)

theorem ec82752_1634_1_1528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_482 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1372 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11068046444225731048600)) (ec82752_1634_1_1521 P)

theorem ec82752_1634_1_1530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)) (ec82752_1634_1_447 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_543 ec82752_1634_1_241) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1421 P ec82752_1634_1_241 (ec82752_1634_1_447 P) (ec82752_1634_1_1108 P) (ec82752_1634_1_1525 P)

theorem ec82752_1634_1_1531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_241 (ec82752_1634_1_1108 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_241 (ec82752_1634_1_447 P) (ec82752_1634_1_1108 P) (ec82752_1634_1_1525 P)

theorem ec82752_1634_1_1533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_431 (ec82752_1634_1_1330 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_431 (ec82752_1634_1_617 P) (ec82752_1634_1_1330 P) (ec82752_1634_1_1526 P C f A j)

theorem ec82752_1634_1_1534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_158 (ec82752_1634_1_991 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_158 ec82752_1634_1_456 (ec82752_1634_1_991 P) (ec82752_1634_1_1531 P)

theorem ec82752_1634_1_1535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_96 (ec82752_1634_1_856 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_96 (ec82752_1634_1_131 P) (ec82752_1634_1_856 P) (ec82752_1634_1_1534 P)

theorem ec82752_1634_1_1536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_405 (ec82752_1634_1_1312 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_405 (ec82752_1634_1_611 P) (ec82752_1634_1_1312 P) (ec82752_1634_1_1533 P C f A j)

theorem ec82752_1634_1_1537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) ec82752_1634_1_19 ec82752_1634_1_306 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1418 P ec82752_1634_1_19 (ec82752_1634_1_596 P) ec82752_1634_1_306 (ec82752_1634_1_1535 P)

theorem ec82752_1634_1_1538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_543 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1419 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13948586106639804443008369164288)) (ec82752_1634_1_1537 P)

theorem ec82752_1634_1_1539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_543 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1421 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13948586106639804443008369164288)) (ec82752_1634_1_1537 P)

theorem ec82752_1634_1_1543 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_918 (Nat.add ec82752_1634_1_715 ec82752_1634_1_1076) (Bool.or Bool.true Bool.true) :=
  ec82752_1634_1_933 ec82752_1634_1_715 ec82752_1634_1_1076 Bool.true Bool.true (ec82752_1634_1_928 ec82752_1634_1_664 Bool.true (nat_lit 38399) (ec82752_1634_1_931 ec82752_1634_1_186 ec82752_1634_1_128 ec82752_1634_1_380 ec82752_1634_1_429 (ec82752_1634_1_1054 (nat_lit 69) ec82752_1634_1_1332) (ec82752_1634_1_936 ec82752_1634_1_69 ec82752_1634_1_408 (nat_lit 100) (ec82752_1634_1_921 ec82752_1634_1_157 ec82752_1634_1_69 ec82752_1634_1_610 ec82752_1634_1_920)) ec82752_1634_1_1488)) (ec82752_1634_1_933 ec82752_1634_1_625 ec82752_1634_1_886 Bool.true Bool.false (ec82752_1634_1_928 ec82752_1634_1_562 Bool.true (nat_lit 99) (ec82752_1634_1_931 ec82752_1634_1_176 ec82752_1634_1_116 ec82752_1634_1_394 ec82752_1634_1_362 (ec82752_1634_1_1054 (nat_lit 61479) ec82752_1634_1_1332) (ec82752_1634_1_936 ec82752_1634_1_77 ec82752_1634_1_269 (nat_lit 6400) (ec82752_1634_1_921 (nat_lit 1) ec82752_1634_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec82752_1634_1_1331)) (ec82752_1634_1_237 ec82752_1634_1_604 (Nat.add ec82752_1634_1_634 ec82752_1634_1_553) ec82752_1634_1_176 ec82752_1634_1_116 (Nat.mul (nat_lit 61479) ec82752_1634_1_295) (Nat.mul (nat_lit 6400) ec82752_1634_1_229) (ec82752_1634_1_770 ec82752_1634_1_124 ec82752_1634_1_295 (nat_lit 61479) (ec82752_1634_1_742 ec82752_1634_1_30 ec82752_1634_1_124 ec82752_1634_1_213 ec82752_1634_1_1183)) (ec82752_1634_1_755 ec82752_1634_1_77 ec82752_1634_1_229 (nat_lit 6400) (ec82752_1634_1_746 (nat_lit 1) ec82752_1634_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec82752_1634_1_1253)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_740 ec82752_1634_1_634 ec82752_1634_1_553 Bool.true Bool.false (ec82752_1634_1_765 ec82752_1634_1_569 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_740 ec82752_1634_1_179 ec82752_1634_1_115 ec82752_1634_1_335 ec82752_1634_1_381 (ec82752_1634_1_755 ec82752_1634_1_124 ec82752_1634_1_272 (nat_lit 20493) (ec82752_1634_1_746 ec82752_1634_1_30 ec82752_1634_1_124 ec82752_1634_1_213 ec82752_1634_1_1183)) (ec82752_1634_1_770 ec82752_1634_1_72 ec82752_1634_1_338 (nat_lit 12800) (ec82752_1634_1_742 ec82752_1634_1_87 ec82752_1634_1_72 ec82752_1634_1_448 ec82752_1634_1_738)) (ec82752_1634_1_228 ec82752_1634_1_865 (Nat.add ec82752_1634_1_582 ec82752_1634_1_632) ec82752_1634_1_179 ec82752_1634_1_115 ec82752_1634_1_270 (Nat.mul (nat_lit 12800) ec82752_1634_1_278) (ec82752_1634_1_965 ec82752_1634_1_124 ec82752_1634_1_207 (nat_lit 20493) (ec82752_1634_1_958 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec82752_1634_1_1299)) (ec82752_1634_1_970 ec82752_1634_1_72 ec82752_1634_1_278 (nat_lit 12800) (ec82752_1634_1_953 ec82752_1634_1_23 ec82752_1634_1_72 ec82752_1634_1_309 ec82752_1634_1_1249)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_940 ec82752_1634_1_582 ec82752_1634_1_632 Bool.true Bool.false (ec82752_1634_1_968 ec82752_1634_1_538 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_940 ec82752_1634_1_186 ec82752_1634_1_477 ec82752_1634_1_304 ec82752_1634_1_375 (ec82752_1634_1_970 ec82752_1634_1_124 ec82752_1634_1_197 (nat_lit 69) (ec82752_1634_1_953 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec82752_1634_1_1299)) (ec82752_1634_1_965 ec82752_1634_1_456 ec82752_1634_1_356 (nat_lit 100) (ec82752_1634_1_958 ec82752_1634_1_101 ec82752_1634_1_456 ec82752_1634_1_449 ec82752_1634_1_959)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec82752_1634_1_968 ec82752_1634_1_558 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec82752_1634_1_940 ec82752_1634_1_479 ec82752_1634_1_123 ec82752_1634_1_387 ec82752_1634_1_342 (ec82752_1634_1_970 ec82752_1634_1_456 ec82752_1634_1_355 (nat_lit 594) (ec82752_1634_1_953 ec82752_1634_1_101 ec82752_1634_1_456 ec82752_1634_1_449 ec82752_1634_1_959)) (ec82752_1634_1_965 ec82752_1634_1_72 ec82752_1634_1_298 (nat_lit 256) (ec82752_1634_1_958 ec82752_1634_1_23 ec82752_1634_1_72 ec82752_1634_1_309 ec82752_1634_1_1249)) ec82752_1634_1_326)))))) (ec82752_1634_1_765 ec82752_1634_1_510 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_740 ec82752_1634_1_120 ec82752_1634_1_77 ec82752_1634_1_391 ec82752_1634_1_217 (ec82752_1634_1_755 ec82752_1634_1_72 ec82752_1634_1_359 (nat_lit 6) (ec82752_1634_1_746 ec82752_1634_1_87 ec82752_1634_1_72 ec82752_1634_1_448 ec82752_1634_1_738)) (ec82752_1634_1_742 (nat_lit 1) ec82752_1634_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec82752_1634_1_1253) ec82752_1634_1_191)))))) (ec82752_1634_1_928 ec82752_1634_1_849 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_918 ec82752_1634_1_271 ec82752_1634_1_66 ec82752_1634_1_608 ec82752_1634_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec82752_1634_1_918 ec82752_1634_1_112 ec82752_1634_1_77 ec82752_1634_1_423 ec82752_1634_1_307 (ec82752_1634_1_938 ec82752_1634_1_69 ec82752_1634_1_416 (nat_lit 6) (ec82752_1634_1_916 ec82752_1634_1_157 ec82752_1634_1_69 ec82752_1634_1_610 ec82752_1634_1_920)) (ec82752_1634_1_916 (nat_lit 1) ec82752_1634_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec82752_1634_1_1331)) (ec82752_1634_1_921 ec82752_1634_1_84 ec82752_1634_1_66 ec82752_1634_1_454 ec82752_1634_1_1234) ec82752_1634_1_319)))

theorem ec82752_1634_1_1552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.mul (Nat.succ (nat_lit 49)) ec82752_1634_1_1036) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1386 P ec82752_1634_1_1036 Bool.false (nat_lit 49) (ec82752_1634_1_1384 P (ec82752_1634_1_452 P) (ec82752_1634_1_483 P) ec82752_1634_1_709 ec82752_1634_1_613 (ec82752_1634_1_1373 P ec82752_1634_1_336 (ec82752_1634_1_452 P) (ec82752_1634_1_1255 P) (ec82752_1634_1_1499 P)) (ec82752_1634_1_1364 P ec82752_1634_1_141 (ec82752_1634_1_483 P) (ec82752_1634_1_1088 P) (ec82752_1634_1_1511 P)) (ec82752_1634_1_470 P))

theorem ec82752_1634_1_1558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_483 P) (ec82752_1634_1_70 P))) (Nat.add ec82752_1634_1_595 ec82752_1634_1_688) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec82752_1634_1_1365 P) (ec82752_1634_1_483 P) (ec82752_1634_1_70 P) ec82752_1634_1_595 ec82752_1634_1_688 (ec82752_1634_1_1373 P ec82752_1634_1_141 (ec82752_1634_1_483 P) (ec82752_1634_1_1088 P) (ec82752_1634_1_1511 P)) (ec82752_1634_1_1373 P ec82752_1634_1_276 (ec82752_1634_1_70 P) (ec82752_1634_1_1232 P) (ec82752_1634_1_1502 P))

theorem ec82752_1634_1_1559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_596 P) (ec82752_1634_1_107 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_507 ec82752_1634_1_782) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1378 P (ec82752_1634_1_596 P) (ec82752_1634_1_107 P) ec82752_1634_1_507 ec82752_1634_1_782 (ec82752_1634_1_1373 P (nat_lit 1) (ec82752_1634_1_596 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709551695800)) (ec82752_1634_1_1523 P)) (ec82752_1634_1_1382 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_766 (nat_lit 385) (ec82752_1634_1_1373 P ec82752_1634_1_414 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1303 P) (ec82752_1634_1_1479 P)))

theorem ec82752_1634_1_1560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_627 P)) (ec82752_1634_1_497 ec82752_1634_1_29) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 11068046444225731048600) ec82752_1634_1_482 (Nat.add (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) (Nat.mul (Nat.succ n) (Nat.add (ec82752_1634_1_497 ec82752_1634_1_29) (Nat.add ec82752_1634_1_752 ec82752_1634_1_655))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) Bool.true → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1025 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P) (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) (ec82752_1634_1_1025 P) (ec82752_1634_1_627 P) (Nat.add ec82752_1634_1_752 ec82752_1634_1_655) (ec82752_1634_1_497 ec82752_1634_1_29) (ec82752_1634_1_1383 P (ec82752_1634_1_788 P) ec82752_1634_1_481 ec82752_1634_1_752 ec82752_1634_1_655 (ec82752_1634_1_1372 P ec82752_1634_1_415 (ec82752_1634_1_788 P) (ec82752_1634_1_1288 P) (ec82752_1634_1_1480 P)) (ec82752_1634_1_1387 P ec82752_1634_1_456 ec82752_1634_1_607 (nat_lit 2) (ec82752_1634_1_1372 P ec82752_1634_1_134 ec82752_1634_1_456 (ec82752_1634_1_1062 P) (ec82752_1634_1_1509 P))))

theorem ec82752_1634_1_1561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_507 ec82752_1634_1_782) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1559 P (ec82752_1634_1_1100 P)

theorem ec82752_1634_1_1562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_788 P) (ec82752_1634_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_772 ec82752_1634_1_1057) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1380 P (ec82752_1634_1_788 P) (ec82752_1634_1_733 P) ec82752_1634_1_772 ec82752_1634_1_1057 (ec82752_1634_1_1367 P ec82752_1634_1_415 (ec82752_1634_1_788 P) (ec82752_1634_1_1288 P) (ec82752_1634_1_1480 P)) (ec82752_1634_1_1383 P (ec82752_1634_1_659 P) (ec82752_1634_1_70 P) ec82752_1634_1_786 ec82752_1634_1_651 (ec82752_1634_1_1372 P ec82752_1634_1_443 (ec82752_1634_1_659 P) (ec82752_1634_1_1319 P) (ec82752_1634_1_1470 P)) (ec82752_1634_1_1372 P ec82752_1634_1_212 (ec82752_1634_1_70 P) (ec82752_1634_1_1178 P) (ec82752_1634_1_1505 P)))

theorem ec82752_1634_1_1564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_556 ec82752_1634_1_736) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1379 P ec82752_1634_1_165 (ec82752_1634_1_447 P) ec82752_1634_1_556 ec82752_1634_1_736 (ec82752_1634_1_1382 P ec82752_1634_1_124 ec82752_1634_1_534 (nat_lit 18446744073709551616) (ec82752_1634_1_1373 P ec82752_1634_1_16 ec82752_1634_1_124 (ec82752_1634_1_693 P) (ec82752_1634_1_1519 P))) (ec82752_1634_1_1364 P ec82752_1634_1_384 (ec82752_1634_1_447 P) (ec82752_1634_1_1283 P) (ec82752_1634_1_1491 P))

theorem ec82752_1634_1_1568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1112 ec82752_1634_1_1103) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1112 ec82752_1634_1_1103 Bool.false Bool.false (ec82752_1634_1_1377 P ec82752_1634_1_1095 Bool.false (nat_lit 49) (ec82752_1634_1_1380 P (ec82752_1634_1_659 P) (ec82752_1634_1_611 P) ec82752_1634_1_789 ec82752_1634_1_840 (ec82752_1634_1_1367 P ec82752_1634_1_443 (ec82752_1634_1_659 P) (ec82752_1634_1_1319 P) (ec82752_1634_1_1470 P)) (ec82752_1634_1_1372 P ec82752_1634_1_459 (ec82752_1634_1_611 P) (ec82752_1634_1_1339 P) (ec82752_1634_1_1371 P)) (ec82752_1634_1_636 P))) (ec82752_1634_1_1377 P ec82752_1634_1_1092 Bool.false (nat_lit 49) (ec82752_1634_1_1380 P (ec82752_1634_1_611 P) (ec82752_1634_1_108 P) ec82752_1634_1_841 ec82752_1634_1_754 (ec82752_1634_1_1367 P ec82752_1634_1_459 (ec82752_1634_1_611 P) (ec82752_1634_1_1339 P) (ec82752_1634_1_1371 P)) (ec82752_1634_1_1375 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_728 (nat_lit 383) (ec82752_1634_1_1367 P ec82752_1634_1_379 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1274 P) (ec82752_1634_1_1492 P))) (ec82752_1634_1_1102 P)))

theorem ec82752_1634_1_1569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_483 P) (ec82752_1634_1_452 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_680 ec82752_1634_1_578) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1385 P (ec82752_1634_1_452 P) (ec82752_1634_1_483 P) ec82752_1634_1_680 ec82752_1634_1_578 (ec82752_1634_1_1367 P ec82752_1634_1_279 (ec82752_1634_1_452 P) (ec82752_1634_1_1211 P) (ec82752_1634_1_1501 P)) (ec82752_1634_1_1372 P ec82752_1634_1_97 (ec82752_1634_1_483 P) (ec82752_1634_1_866 P) (ec82752_1634_1_1513 P))

theorem ec82752_1634_1_1571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_680 ec82752_1634_1_578) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1569 P (ec82752_1634_1_470 P)

theorem ec82752_1634_1_1573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) ec82752_1634_1_1081 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1045 ec82752_1634_1_1081) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1045 ec82752_1634_1_1081 Bool.false Bool.false (ec82752_1634_1_1552 P)

theorem ec82752_1634_1_1576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1365 P) (ec82752_1634_1_627 P) ec82752_1634_1_575 → @Eq.{1} Real (ec82752_1634_1_627 P) (ec82752_1634_1_550 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1026 ec82752_1634_1_575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1384 P (ec82752_1634_1_550 P) (ec82752_1634_1_627 P) ec82752_1634_1_1026 ec82752_1634_1_575 (ec82752_1634_1_1558 P)

theorem ec82752_1634_1_1577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.mul (Nat.succ (nat_lit 49)) ec82752_1634_1_1037) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1386 P ec82752_1634_1_1037 Bool.false (nat_lit 49) (ec82752_1634_1_1561 P)

theorem ec82752_1634_1_1578 :
    @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 ec82752_1634_1_127 :=
  ec82752_1634_1_259 ec82752_1634_1_816 (Nat.add ec82752_1634_1_715 ec82752_1634_1_1076) ec82752_1634_1_168 ec82752_1634_1_127 (Nat.mul (nat_lit 3519) ec82752_1634_1_332) (Nat.mul (nat_lit 256) ec82752_1634_1_389) (ec82752_1634_1_936 ec82752_1634_1_124 ec82752_1634_1_332 (nat_lit 3519) (ec82752_1634_1_921 ec82752_1634_1_25 ec82752_1634_1_124 ec82752_1634_1_201 ec82752_1634_1_1300)) (ec82752_1634_1_938 ec82752_1634_1_66 ec82752_1634_1_389 (nat_lit 256) (ec82752_1634_1_916 ec82752_1634_1_84 ec82752_1634_1_66 ec82752_1634_1_454 ec82752_1634_1_1234)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec82752_1634_1_1543

theorem ec82752_1634_1_1587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.mul (Nat.succ (nat_lit 49)) ec82752_1634_1_1011) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1377 P ec82752_1634_1_1011 Bool.false (nat_lit 49) (ec82752_1634_1_1571 P)

theorem ec82752_1634_1_1588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_483 P) (ec82752_1634_1_70 P))) (Nat.add ec82752_1634_1_560 ec82752_1634_1_649) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec82752_1634_1_1369 P) (ec82752_1634_1_483 P) (ec82752_1634_1_70 P) ec82752_1634_1_560 ec82752_1634_1_649 (ec82752_1634_1_1367 P ec82752_1634_1_97 (ec82752_1634_1_483 P) (ec82752_1634_1_866 P) (ec82752_1634_1_1513 P)) (ec82752_1634_1_1367 P ec82752_1634_1_212 (ec82752_1634_1_70 P) (ec82752_1634_1_1178 P) (ec82752_1634_1_1505 P))

theorem ec82752_1634_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_532 ec82752_1634_1_702) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1381 P ec82752_1634_1_165 (ec82752_1634_1_447 P) ec82752_1634_1_532 ec82752_1634_1_702 (ec82752_1634_1_1375 P ec82752_1634_1_124 ec82752_1634_1_504 (nat_lit 18446744073709551616) (ec82752_1634_1_1367 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11068046444225731048600)) (ec82752_1634_1_1521 P))) (ec82752_1634_1_1372 P ec82752_1634_1_331 (ec82752_1634_1_447 P) (ec82752_1634_1_1240 P) (ec82752_1634_1_1497 P))

theorem ec82752_1634_1_1594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) ec82752_1634_1_1323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1265 ec82752_1634_1_1323) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1265 ec82752_1634_1_1323 Bool.false Bool.true (ec82752_1634_1_1568 P)

theorem ec82752_1634_1_1596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_994 (Nat.add ec82752_1634_1_256 ec82752_1634_1_385) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_994 ec82752_1634_1_168 ec82752_1634_1_127 ec82752_1634_1_256 ec82752_1634_1_385 (ec82752_1634_1_1008 ec82752_1634_1_124 ec82752_1634_1_242 (nat_lit 3519) (ec82752_1634_1_1003 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec82752_1634_1_1322)) (ec82752_1634_1_1009 ec82752_1634_1_66 ec82752_1634_1_354 (nat_lit 256) (ec82752_1634_1_997 ec82752_1634_1_79 ec82752_1634_1_66 ec82752_1634_1_780 ec82752_1634_1_1001)) ec82752_1634_1_1578

theorem ec82752_1634_1_1598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) ec82752_1634_1_1066 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1030 ec82752_1634_1_1066) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1030 ec82752_1634_1_1066 Bool.false Bool.false (ec82752_1634_1_1587 P)

theorem ec82752_1634_1_1599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1369 P) (ec82752_1634_1_627 P) ec82752_1634_1_533 → @Eq.{1} Real (ec82752_1634_1_627 P) (ec82752_1634_1_550 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1000 ec82752_1634_1_533) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1385 P (ec82752_1634_1_550 P) (ec82752_1634_1_627 P) ec82752_1634_1_1000 ec82752_1634_1_533 (ec82752_1634_1_1588 P)

theorem ec82752_1634_1_1601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_994 ec82752_1634_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_994 (Nat.add ec82752_1634_1_531 ec82752_1634_1_548) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_994 ec82752_1634_1_531 ec82752_1634_1_548 Bool.true Bool.false ec82752_1634_1_1596

theorem ec82752_1634_1_1614 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_994 (Nat.add ec82752_1634_1_531 ec82752_1634_1_548) (Bool.or Bool.true Bool.false) :=
  ec82752_1634_1_1601 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_994 ec82752_1634_1_522 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_994 ec82752_1634_1_66 ec82752_1634_1_524 ec82752_1634_1_360 ec82752_1634_1_305 (ec82752_1634_1_1003 ec82752_1634_1_79 ec82752_1634_1_66 ec82752_1634_1_780 ec82752_1634_1_1001) (ec82752_1634_1_997 ec82752_1634_1_46 ec82752_1634_1_524 ec82752_1634_1_290 ec82752_1634_1_1262) ec82752_1634_1_905))

theorem ec82752_1634_1_1615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_477 ec82752_1634_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_674 ec82752_1634_1_561) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1379 P ec82752_1634_1_477 ec82752_1634_1_189 ec82752_1634_1_674 ec82752_1634_1_561 (ec82752_1634_1_1382 P ec82752_1634_1_456 ec82752_1634_1_650 (nat_lit 100) (ec82752_1634_1_1373 P ec82752_1634_1_194 ec82752_1634_1_456 (ec82752_1634_1_1198 P) (ec82752_1634_1_1507 P))) (ec82752_1634_1_1374 P ec82752_1634_1_124 ec82752_1634_1_541 (nat_lit 70) (ec82752_1634_1_1522 P))

theorem ec82752_1634_1_1617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_674 ec82752_1634_1_561) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1615 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec82752_1634_1_1629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_477 ec82752_1634_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_646 ec82752_1634_1_539) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1381 P ec82752_1634_1_477 ec82752_1634_1_189 ec82752_1634_1_646 ec82752_1634_1_539 (ec82752_1634_1_1375 P ec82752_1634_1_456 ec82752_1634_1_597 (nat_lit 100) (ec82752_1634_1_1367 P ec82752_1634_1_134 ec82752_1634_1_456 (ec82752_1634_1_1062 P) (ec82752_1634_1_1509 P))) (ec82752_1634_1_1387 P ec82752_1634_1_124 ec82752_1634_1_506 (nat_lit 70) (ec82752_1634_1_1528 P))

theorem ec82752_1634_1_1631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_646 ec82752_1634_1_539) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1629 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec82752_1634_1_1632 :
    @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 ec82752_1634_1_566 :=
  ec82752_1634_1_244 ec82752_1634_1_909 ec82752_1634_1_929 ec82752_1634_1_168 ec82752_1634_1_566 ec82752_1634_1_277 ec82752_1634_1_358 (ec82752_1634_1_1009 ec82752_1634_1_124 ec82752_1634_1_234 (nat_lit 3519) (ec82752_1634_1_997 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec82752_1634_1_1322)) (ec82752_1634_1_1008 ec82752_1634_1_524 ec82752_1634_1_284 (nat_lit 256) (ec82752_1634_1_1003 ec82752_1634_1_46 ec82752_1634_1_524 ec82752_1634_1_290 ec82752_1634_1_1262)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec82752_1634_1_1614

theorem ec82752_1634_1_1647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_256 ec82752_1634_1_351) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1466 P ec82752_1634_1_1632

theorem ec82752_1634_1_1649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) ec82752_1634_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1209 P (ec82752_1634_1_1647 P)

theorem ec82752_1634_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18446744073709551695800) ec82752_1634_1_489 (Nat.add (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) (Nat.mul (Nat.succ n) (Nat.add (ec82752_1634_1_500 ec82752_1634_1_90) (Nat.add ec82752_1634_1_785 ec82752_1634_1_667))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)) (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) Bool.true → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1023 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P) (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) (ec82752_1634_1_1023 P) (ec82752_1634_1_627 P) (Nat.add ec82752_1634_1_785 ec82752_1634_1_667) (ec82752_1634_1_500 ec82752_1634_1_90) (ec82752_1634_1_1388 P (ec82752_1634_1_797 P) ec82752_1634_1_481 ec82752_1634_1_785 ec82752_1634_1_667 (ec82752_1634_1_1364 P ec82752_1634_1_427 (ec82752_1634_1_797 P) (ec82752_1634_1_1314 P) (ec82752_1634_1_1469 P)) (ec82752_1634_1_1374 P ec82752_1634_1_456 ec82752_1634_1_647 (nat_lit 2) (ec82752_1634_1_1364 P ec82752_1634_1_194 ec82752_1634_1_456 (ec82752_1634_1_1198 P) (ec82752_1634_1_1507 P)))) (ec82752_1634_1_1373 P ec82752_1634_1_90 (ec82752_1634_1_627 P) (ec82752_1634_1_851 P) (ec82752_1634_1_1514 P))

theorem ec82752_1634_1_1663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18446744073709551695800) ec82752_1634_1_489 (Nat.add (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec82752_1634_1_500 ec82752_1634_1_90) (Nat.add ec82752_1634_1_785 ec82752_1634_1_667))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)) (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) Bool.true → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1023 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1662 P (nat_lit 49)

theorem ec82752_1634_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec82752_1634_1_489 (ec82752_1634_1_1360 P)) (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) Bool.true → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1023 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1663 P (@Eq.refl.{1} Bool Bool.true)

theorem ec82752_1634_1_1681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 11068046444225731048600) ec82752_1634_1_482 (Nat.add (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) (Nat.mul (Nat.succ n) (Nat.add (ec82752_1634_1_497 ec82752_1634_1_29) (Nat.add ec82752_1634_1_752 ec82752_1634_1_655))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) Bool.true → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1025 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1560 P (ec82752_1634_1_1367 P ec82752_1634_1_29 (ec82752_1634_1_627 P) ec82752_1634_1_300 (ec82752_1634_1_1517 P))

theorem ec82752_1634_1_1682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 11068046444225731048600) ec82752_1634_1_482 (Nat.add (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec82752_1634_1_497 ec82752_1634_1_29) (Nat.add ec82752_1634_1_752 ec82752_1634_1_655))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) Bool.true → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1025 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1681 P (nat_lit 49)

theorem ec82752_1634_1_1683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225731048600) ec82752_1634_1_482 (ec82752_1634_1_1359 P)) (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) Bool.true → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1025 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1682 P (@Eq.refl.{1} Bool Bool.true)

theorem ec82752_1634_1_1687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_627 P) (ec82752_1634_1_550 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1026 ec82752_1634_1_575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1576 P (ec82752_1634_1_1364 P ec82752_1634_1_90 (ec82752_1634_1_627 P) (ec82752_1634_1_851 P) (ec82752_1634_1_1514 P))

theorem ec82752_1634_1_1704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_627 P) (ec82752_1634_1_550 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1000 ec82752_1634_1_533) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1599 P (ec82752_1634_1_1372 P ec82752_1634_1_29 (ec82752_1634_1_627 P) ec82752_1634_1_300 (ec82752_1634_1_1517 P))

theorem ec82752_1634_1_1718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1045 ec82752_1634_1_1081) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1573 P (ec82752_1634_1_1386 P ec82752_1634_1_1069 Bool.false (nat_lit 49) (ec82752_1634_1_1384 P (ec82752_1634_1_80 P) (ec82752_1634_1_452 P) ec82752_1634_1_795 ec82752_1634_1_714 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec82752_1634_1_1365 P) (ec82752_1634_1_76 P) ec82752_1634_1_795 (ec82752_1634_1_1374 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_749 (nat_lit 380) (ec82752_1634_1_1490 P))) (ec82752_1634_1_1364 P ec82752_1634_1_336 (ec82752_1634_1_452 P) (ec82752_1634_1_1255 P) (ec82752_1634_1_1499 P)) (ec82752_1634_1_943 P)))

theorem ec82752_1634_1_1737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_626 ec82752_1634_1_1013) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_626 ec82752_1634_1_1013 Bool.true Bool.true (ec82752_1634_1_1386 P ec82752_1634_1_564 Bool.true (nat_lit 4611686018427387903929) (ec82752_1634_1_1379 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_1365 P)) (ec82752_1634_1_1522 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec82752_1634_1_1617 P)

theorem ec82752_1634_1_1743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1030 ec82752_1634_1_1066) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1598 P (ec82752_1634_1_1377 P ec82752_1634_1_1060 Bool.false (nat_lit 49) (ec82752_1634_1_1385 P (ec82752_1634_1_80 P) (ec82752_1634_1_452 P) ec82752_1634_1_763 ec82752_1634_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec82752_1634_1_1369 P) (ec82752_1634_1_76 P) ec82752_1634_1_763 (ec82752_1634_1_1387 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_723 (nat_lit 380) (ec82752_1634_1_1498 P))) (ec82752_1634_1_1372 P ec82752_1634_1_279 (ec82752_1634_1_452 P) (ec82752_1634_1_1211 P) (ec82752_1634_1_1501 P)) (ec82752_1634_1_943 P)))

theorem ec82752_1634_1_1750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) ec82752_1634_1_1304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1154 ec82752_1634_1_1304) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1154 ec82752_1634_1_1304 Bool.true Bool.false (ec82752_1634_1_1737 P)

theorem ec82752_1634_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_586 ec82752_1634_1_987) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_586 ec82752_1634_1_987 Bool.true Bool.true (ec82752_1634_1_1377 P ec82752_1634_1_535 Bool.true (nat_lit 2767011611056432742329) (ec82752_1634_1_1381 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_1369 P)) (ec82752_1634_1_1528 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec82752_1634_1_1631 P)

theorem ec82752_1634_1_1761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) ec82752_1634_1_1296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1113 ec82752_1634_1_1296) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1113 ec82752_1634_1_1296 Bool.true Bool.false (ec82752_1634_1_1757 P)

theorem ec82752_1634_1_2002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) (x y : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_557 P) (ec82752_1634_1_1963 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1965 P i) (ec82752_1634_1_1886 P i) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec82752_1634_1_412 P)) x y)) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1914 P i)) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_557 P) (ec82752_1634_1_1963 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1965 P i) (ec82752_1634_1_1886 P i) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_557 P) (ec82752_1634_1_1963 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1965 P i) (ec82752_1634_1_1886 P i) y)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) ↦ @map_mul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_557 P) (ec82752_1634_1_1963 P i)) (ec82752_1634_1_412 P) (ec82752_1634_1_1914 P i) (ec82752_1634_1_1965 P i) (@MonoidHomClass.toMulHomClass.{0, 0, 0} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_557 P) (ec82752_1634_1_1963 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_557 P) (ec82752_1634_1_1963 P i) (ec82752_1634_1_1965 P i) (@MonoidHom.instMonoidHomClass.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_557 P) (ec82752_1634_1_1963 P i))) (ec82752_1634_1_1886 P i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


