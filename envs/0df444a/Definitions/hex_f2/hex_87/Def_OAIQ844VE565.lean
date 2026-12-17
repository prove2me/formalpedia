-- Prove2me | Definitions.hex_f2.hex_87.Def_OAIQ844VE565
-- name    : OAIQ844VE565
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:20:59.339484+00:00
-- url     : https://prove2.me/theorems/f2873686-19eb-5a42-a800-950f5dd623bf
-- title:
--   Definitions bundle OAIQ844VE565 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 223 declarations of OpenAI's Lean: 114 definitions and 109 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_653`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_654`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_804`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1018`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1048`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1051`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1096`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1283`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1303`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1316`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1326`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1370`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1386`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1391`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1456`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1676`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1694`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1702`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1706`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1711`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1727`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1737`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1740`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_175` and 74 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE555`, `OAIQ844VE556` and `OAIQ844VE557` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE570`, `OAIQ844VE571`, `OAIQ844VE572` and `OAIQ844VE573`.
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
import Definitions.hex_a2.hex_dd.Def_OAIQ844VE555
import Definitions.hex_c9.hex_46.Def_OAIQ844VE556
import Definitions.hex_d1.hex_3c.Def_OAIQ844VE557

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_5526_1_2811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_273 (ec85815_5526_1_1161 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_273 (ec85815_5526_1_529 P) (ec85815_5526_1_1161 P) (ec85815_5526_1_2790 P C i)

omit hf hc in
theorem ec85815_5526_1_2830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_178 (ec85815_5526_1_1075 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_178 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1075 P) (ec85815_5526_1_2811 P C i)

omit hf hc in
theorem ec85815_5526_1_2831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_178) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_178 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1075 P) (ec85815_5526_1_2811 P C i)

omit hf hc in
theorem ec85815_5526_1_2855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_84 ec85815_5526_1_722 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_84 (ec85815_5526_1_511 P) ec85815_5526_1_722 (ec85815_5526_1_2830 P C i)

omit hf hc in
theorem ec85815_5526_1_2856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_511 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_84 (ec85815_5526_1_511 P) ec85815_5526_1_722 (ec85815_5526_1_2830 P C i)

omit hf hc in
theorem ec85815_5526_1_2871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_37 ec85815_5526_1_331 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_37 ec85815_5526_1_519 ec85815_5526_1_331 (ec85815_5526_1_2855 P C i)

omit hf hc in
theorem ec85815_5526_1_2872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) ec85815_5526_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_37 ec85815_5526_1_519 ec85815_5526_1_331 (ec85815_5526_1_2855 P C i)

omit hf hc in
theorem ec85815_5526_1_2892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231127295876)) (ec85815_5526_1_2871 P C i)

omit hf hc in
theorem ec85815_5526_1_2893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) ec85815_5526_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231127295876)) (ec85815_5526_1_2871 P C i)

omit hf hc in
theorem ec85815_5526_1_2895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5526_1_519) (Nat.mul (nat_lit 100) ec85815_5526_1_1011) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2036 P C i ec85815_5526_1_519 ec85815_5526_1_1011 (nat_lit 100) (ec85815_5526_1_2872 P C i)

omit hf hc in
theorem ec85815_5526_1_2907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5526_1_134)) (Nat.mul (nat_lit 69) ec85815_5526_1_980) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2033 P C i ec85815_5526_1_134 ec85815_5526_1_980 (nat_lit 69) (ec85815_5526_1_2892 P C i)

omit hf hc in
theorem ec85815_5526_1_2930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add (nat_lit 0) ec85815_5526_1_966) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2037 P C i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 (nat_lit 0) ec85815_5526_1_966 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5526_1_2030 P C i)) (ec85815_5526_1_2893 P C i)

omit hf hc in
theorem ec85815_5526_1_2931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add (nat_lit 0) ec85815_5526_1_966) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2930 P C i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_5526_1_2934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) ec85815_5526_1_544 ec85815_5526_1_1029 → @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1013 ec85815_5526_1_1029) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2037 P C i ec85815_5526_1_197 ec85815_5526_1_544 ec85815_5526_1_1013 ec85815_5526_1_1029 (ec85815_5526_1_2907 P C i)

omit hf hc in
theorem ec85815_5526_1_2940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 15614216191)) ec85815_5526_1_1004) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1004 Bool.true (nat_lit 15614216191) (ec85815_5526_1_2931 P C i)

omit hf hc in
theorem ec85815_5526_1_2960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1431 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1049 ec85815_5526_1_1431) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1049 ec85815_5526_1_1431 Bool.true Bool.true (ec85815_5526_1_2940 P C i)

omit hf hc in
theorem ec85815_5526_1_3212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1013 ec85815_5526_1_1029) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2934 P C i (ec85815_5526_1_2895 P C i)

omit hf hc in
theorem ec85815_5526_1_3213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1013 ec85815_5526_1_1029) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3212 P C i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_5526_1_3217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 227174399)) ec85815_5526_1_1420) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1420 Bool.true (nat_lit 227174399) (ec85815_5526_1_3213 P C i)

omit hf hc in
theorem ec85815_5526_1_3335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1049 ec85815_5526_1_1431) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2960 P C i (ec85815_5526_1_3217 P C i)

omit hf hc in
theorem ec85815_5526_1_3459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1583 P C) (ec85815_5526_1_611 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1583 P C) (ec85815_5526_1_611 P C f i)) (ec85815_5526_1_3458 P C f hf i)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_741 :
    Nat :=
  ec85815_6426_1_34 ec85815_6426_1_739

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_788 :
    Nat :=
  Nat.add ec85815_6426_1_752 ec85815_6426_1_741

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_845 :
    Nat :=
  Nat.add ec85815_6426_1_788 ec85815_6426_1_793

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_875 :
    Nat :=
  Nat.add ec85815_6426_1_814 ec85815_6426_1_845

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_878 :
    Nat :=
  Nat.add ec85815_6426_1_873 ec85815_6426_1_875

omit hf hc in
theorem ec85815_6426_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (Nat.add ec85815_6426_1_877 ec85815_6426_1_878) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6176709667332) ec85815_6426_1_411 (Nat.add ec85815_6426_1_877 ec85815_6426_1_878)) Bool.true → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) (Nat.add ec85815_6426_1_877 ec85815_6426_1_878)

omit hf hc in
theorem ec85815_6426_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_877 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_878 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_877 ec85815_6426_1_878) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_877 ec85815_6426_1_878

omit hf hc in
theorem ec85815_6426_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_877 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_878 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_877 ec85815_6426_1_878) (Bool.or Bool.true t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_891 P C f ν Bool.true

omit hf hc in
theorem ec85815_6426_1_893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_877 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_878 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_877 ec85815_6426_1_878) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_892 P C f ν Bool.true

omit hf hc in
theorem ec85815_6426_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_741 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_752 ec85815_6426_1_741) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_752 ec85815_6426_1_741 Bool.false Bool.false (ec85815_6426_1_1226 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 101580799)) ec85815_6426_1_739) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_739 Bool.false (nat_lit 101580799) (ec85815_6426_1_1315 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_752 ec85815_6426_1_741) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_1234 P C f ν hf (ec85815_6426_1_1319 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_793 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_788 ec85815_6426_1_793) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_788 ec85815_6426_1_793 Bool.false Bool.true (ec85815_6426_1_1384 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_878 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_877 ec85815_6426_1_878) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_893 P C f ν (ec85815_6426_1_1423 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_875 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_873 ec85815_6426_1_875) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_873 ec85815_6426_1_875 Bool.false Bool.true (ec85815_6426_1_1432 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → Not (@LE.le.{0} Real Real.instLE (ec85815_6426_1_272 P C ν) (ec85815_6426_1_321 f)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_6426_1_272 P C ν) (ec85815_6426_1_321 f))) ↦ ec85815_6426_1_890 P C f ν (ec85815_6426_1_1424 P C f ν hf (ec85815_6426_1_1433 P C f ν hf (ec85815_6426_1_1438 P C f ν ec85815_6426_1_814 ec85815_6426_1_845 Bool.true Bool.true (ec85815_6426_1_1438 P C f ν ec85815_6426_1_777 ec85815_6426_1_783 Bool.true Bool.false (ec85815_6426_1_1438 P C f ν ec85815_6426_1_732 ec85815_6426_1_691 Bool.false Bool.true (ec85815_6426_1_1439 P C f ν ec85815_6426_1_731 Bool.false (nat_lit 49) (ec85815_6426_1_1359 P C f ν ((ec85815_6426_1_1437 P C ν).2.2.2.2.1 (ec85815_6426_1_1441 P C f ν h)))) (ec85815_6426_1_1439 P C f ν ec85815_6426_1_689 Bool.true (nat_lit 49) (ec85815_6426_1_1210 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_6426_1_326 f) (ec85815_6426_1_1436 P C ν) (ec85815_6426_1_1440 P C f ν h) (ec85815_6426_1_122 (ec85815_6426_1_418 f) ec85815_6426_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_326 f) (nat_lit 0) ec85815_6426_1_139 (ec85815_6426_1_455 f) (ec85815_6426_1_680 f) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec85815_6426_1_528 f Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_6426_1_445 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_207 f) (nat_lit 0) ec85815_6426_1_111 (ec85815_6426_1_448 f) (ec85815_6426_1_736 f) (ec85815_6426_1_610 P f hf)) (ec85815_6426_1_803 f))))))) (ec85815_6426_1_1344 P C f ν hf (ec85815_6426_1_1439 P C f ν ec85815_6426_1_742 Bool.false (nat_lit 49) (ec85815_6426_1_1318 P C f ν ((ec85815_6426_1_190 P C).2.2.2.2.2.1 (ec85815_6426_1_1442 P C f ν h)))))) (ec85815_6426_1_1385 P C f ν hf (ec85815_6426_1_1371 P C f ν (ec85815_6426_1_1150 P C f m ν hf hc (ec85815_6426_1_1439 P C f ν ec85815_6426_1_670 Bool.false (nat_lit 49) (ec85815_6426_1_1281 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_6426_1_1434 P C) (ec85815_6426_1_319 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.precision_hi P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_6426_1_1434 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_1422 P C (ec85815_6426_1_1442 P C f ν h)))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_6426_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LE.le.{0} Real Real.instLE (ec85815_6426_1_272 P C ν) (ec85815_6426_1_321 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_6426_1_272 P C ν) (ec85815_6426_1_321 f)) (ec85815_6426_1_1443 P C f m ν hf hc)

omit hf hc in
theorem ec85815_6426_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_6426_1_16 P f) (ec85815_6426_1_272 P C ν)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_6426_1_321 f) (ec85815_6426_1_321 f)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @add_le_add.{0} Real Real.instAdd Real.instPreorder (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec85815_6426_1_16 P f) (ec85815_6426_1_321 f) (ec85815_6426_1_272 P C ν) (ec85815_6426_1_321 f) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.leak_le P f hf) (ec85815_6426_1_1444 P C f m ν hf hc)

omit hf hc in
theorem ec85815_6426_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_6426_1_118 (ec85815_6426_1_321 f) (ec85815_6426_1_321 f)) (ec85815_6426_1_207 f) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_6426_1_118 (ec85815_6426_1_16 P f) (ec85815_6426_1_272 P C ν)) (ec85815_6426_1_207 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @LE.le.trans.{0} Real Real.instPreorder (ec85815_6426_1_118 (ec85815_6426_1_16 P f) (ec85815_6426_1_272 P C ν)) (ec85815_6426_1_118 (ec85815_6426_1_321 f) (ec85815_6426_1_321 f)) (ec85815_6426_1_207 f) (ec85815_6426_1_1445 P C f m ν hf hc)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma helper_leak :
    leak P f + ratio P * P.prec C.T / ν ≤ f ^ 4 := by
  exact (ec85815_6426_1_1446 P C f m ν hf hc (@Eq.le Real Real.instPreorder (ec85815_6426_1_40 (@instHAdd Real (@Distrib.toAdd Real (@instDistribOfSemiring Real ec85815_6426_1_117))) (ec85815_6426_1_402 f) (ec85815_6426_1_402 f)) (ec85815_6426_1_207 f) (@add_halves Real ec85815_6426_1_54 (@CharZero.NeZero.two Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real Real.instRing)) (@FloorSemiring.instCharZero Real (@Ring.toSemiring Real Real.instRing) Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing))) (ec85815_6426_1_207 f))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {C : Setup P}

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

omit hL in
theorem ec47247_4868_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4868_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec47247_4868_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_382 P C A k (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4868_1_165

omit hL in
theorem ec47247_4868_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_77 (ec47247_4868_1_266 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_77 (ec47247_4868_1_34 P) (ec47247_4868_1_266 P) (ec47247_4868_1_403 P C A k)

omit hL in
theorem ec47247_4868_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_71 (ec47247_4868_1_244 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_71 (ec47247_4868_1_84 P) (ec47247_4868_1_244 P) (ec47247_4868_1_404 P C A k)

omit hL in
theorem ec47247_4868_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_70 (ec47247_4868_1_229 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_70 ec47247_4868_1_29 (ec47247_4868_1_229 P) (ec47247_4868_1_405 P C A k)

omit hL in
theorem ec47247_4868_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_68 (ec47247_4868_1_220 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_68 ec47247_4868_1_20 (ec47247_4868_1_220 P) (ec47247_4868_1_406 P C A k)

omit hL in
theorem ec47247_4868_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_64 (ec47247_4868_1_215 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4868_1_215 P) (ec47247_4868_1_407 P C A k)

omit hL in
theorem ec47247_4868_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4868_1_137 ec47247_4868_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_376 P C A k ec47247_4868_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4868_1_215 P) (ec47247_4868_1_407 P C A k)

omit hL in
theorem ec47247_4868_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_59 (ec47247_4868_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_59 ec47247_4868_1_22 (ec47247_4868_1_193 P) (ec47247_4868_1_408 P C A k)

omit hL in
theorem ec47247_4868_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_49 ec47247_4868_1_143 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_49 (ec47247_4868_1_80 P) ec47247_4868_1_143 (ec47247_4868_1_410 P C A k)

omit hL in
theorem ec47247_4868_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_33 ec47247_4868_1_116 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_33 ec47247_4868_1_21 ec47247_4868_1_116 (ec47247_4868_1_411 P C A k)

omit hL in
theorem ec47247_4868_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_7 ec47247_4868_1_65 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_7 ec47247_4868_1_82 ec47247_4868_1_65 (ec47247_4868_1_412 P C A k)

omit hL in
theorem ec47247_4868_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4868_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4868_1_137 ec47247_4868_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_379 P C A k ec47247_4868_1_7 ec47247_4868_1_82 ec47247_4868_1_65 (ec47247_4868_1_412 P C A k)

omit hL in
theorem ec47247_4868_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)) ec47247_4868_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4868_1_137 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_376 P C A k (nat_lit 1) ec47247_4868_1_44 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2517562171872202760)) (ec47247_4868_1_413 P C A k)

omit hL in
theorem ec47247_4868_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_4868_1_44) (Nat.mul (nat_lit 1048576) ec47247_4868_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_382 P C A k ec47247_4868_1_44 ec47247_4868_1_147 (nat_lit 1048576) (ec47247_4868_1_415 P C A k)

omit hL in
theorem ec47247_4868_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4868_1_375 P C A k) (Nat.add ec47247_4868_1_245 ec47247_4868_1_277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_388 P C A k ec47247_4868_1_245 ec47247_4868_1_277 Bool.false Bool.false (ec47247_4868_1_381 P C A k ec47247_4868_1_243 Bool.false (nat_lit 12421045361049599) (ec47247_4868_1_386 P C A k ec47247_4868_1_21 ec47247_4868_1_93 ec47247_4868_1_158 ec47247_4868_1_213 (ec47247_4868_1_379 P C A k ec47247_4868_1_33 ec47247_4868_1_21 ec47247_4868_1_116 (ec47247_4868_1_411 P C A k)) (ec47247_4868_1_376 P C A k ec47247_4868_1_133 ec47247_4868_1_93 (ec47247_4868_1_372 P C A k) (ec47247_4868_1_391 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec47247_4868_1_90 Bool.false (nat_lit 1000000) (nat_lit 1) ec47247_4868_1_89))) (ec47247_4868_1_388 P C A k ec47247_4868_1_262 ec47247_4868_1_223 Bool.false Bool.false (ec47247_4868_1_381 P C A k ec47247_4868_1_259 Bool.false (nat_lit 12421045361049599) (ec47247_4868_1_386 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_4868_1_41 ec47247_4868_1_20) ec47247_4868_1_21 ec47247_4868_1_227 ec47247_4868_1_157 (ec47247_4868_1_387 P C A k ec47247_4868_1_41 ec47247_4868_1_20 ec47247_4868_1_166 ec47247_4868_1_168 (ec47247_4868_1_389 P C A k ec47247_4868_1_22 ec47247_4868_1_163 (nat_lit 6) (ec47247_4868_1_379 P C A k ec47247_4868_1_59 ec47247_4868_1_22 (ec47247_4868_1_193 P) (ec47247_4868_1_408 P C A k))) (ec47247_4868_1_379 P C A k ec47247_4868_1_68 ec47247_4868_1_20 (ec47247_4868_1_220 P) (ec47247_4868_1_406 P C A k))) (ec47247_4868_1_376 P C A k ec47247_4868_1_33 ec47247_4868_1_21 ec47247_4868_1_116 (ec47247_4868_1_411 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))) (ec47247_4868_1_381 P C A k ec47247_4868_1_222 Bool.false (nat_lit 74526272166297599) (ec47247_4868_1_386 P C A k ec47247_4868_1_82 ec47247_4868_1_22 ec47247_4868_1_151 ec47247_4868_1_162 (ec47247_4868_1_414 P C A k) (ec47247_4868_1_376 P C A k ec47247_4868_1_59 ec47247_4868_1_22 (ec47247_4868_1_193 P) (ec47247_4868_1_408 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

omit hL in
theorem ec47247_4868_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4868_1_375 P C A k) ec47247_4868_1_288 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4868_1_375 P C A k) (Nat.add ec47247_4868_1_287 ec47247_4868_1_288) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_388 P C A k ec47247_4868_1_287 ec47247_4868_1_288 Bool.false Bool.false (ec47247_4868_1_417 P C A k)

omit hL in
theorem ec47247_4868_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4868_1_375 P C A k) (Nat.add ec47247_4868_1_289 ec47247_4868_1_290) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_388 P C A k ec47247_4868_1_289 ec47247_4868_1_290 Bool.false Bool.false (ec47247_4868_1_388 P C A k ec47247_4868_1_249 ec47247_4868_1_278 Bool.false Bool.false (ec47247_4868_1_384 P C A k (ec47247_4868_1_104 P) (ec47247_4868_1_95 P) ec47247_4868_1_189 ec47247_4868_1_192 (ec47247_4868_1_379 P C A k ec47247_4868_1_92 (ec47247_4868_1_104 P) (ec47247_4868_1_364 P C A k) (ec47247_4868_1_399 P C A k)) (ec47247_4868_1_376 P C A k ec47247_4868_1_100 (ec47247_4868_1_95 P) (ec47247_4868_1_365 P C A k) (ec47247_4868_1_398 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_4868_1_95 P)).2) (ec47247_4868_1_388 P C A k ec47247_4868_1_253 ec47247_4868_1_238 Bool.false Bool.false (ec47247_4868_1_386 P C A k (ec47247_4868_1_125 P) (ec47247_4868_1_134 P) ec47247_4868_1_200 ec47247_4868_1_195 (ec47247_4868_1_379 P C A k ec47247_4868_1_110 (ec47247_4868_1_125 P) (ec47247_4868_1_367 P C A k) (ec47247_4868_1_396 P C A k)) (ec47247_4868_1_376 P C A k ec47247_4868_1_103 (ec47247_4868_1_134 P) (ec47247_4868_1_366 P C A k) (ec47247_4868_1_397 P C A k)) (ec47247_4868_1_127 P).2) (ec47247_4868_1_381 P C A k ec47247_4868_1_232 Bool.false (nat_lit 65535) (ec47247_4868_1_386 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_4868_1_96 P) ec47247_4868_1_169 ec47247_4868_1_184 (ec47247_4868_1_389 P C A k (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4868_1_164 (nat_lit 10000) (ec47247_4868_1_379 P C A k ec47247_4868_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4868_1_215 P) (ec47247_4868_1_407 P C A k))) (ec47247_4868_1_376 P C A k ec47247_4868_1_88 (ec47247_4868_1_96 P) (ec47247_4868_1_275 P) (ec47247_4868_1_401 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_4868_1_96 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_4868_1_76 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))))))) (ec47247_4868_1_388 P C A k ec47247_4868_1_240 ec47247_4868_1_285 Bool.false Bool.false (ec47247_4868_1_384 P C A k (ec47247_4868_1_95 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec47247_4868_1_190 ec47247_4868_1_167 (ec47247_4868_1_379 P C A k ec47247_4868_1_100 (ec47247_4868_1_95 P) (ec47247_4868_1_365 P C A k) (ec47247_4868_1_398 P C A k)) (ec47247_4868_1_390 P C A k (nat_lit 3) (ec47247_4868_1_409 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_4868_1_95 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_4868_1_78 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))))) (ec47247_4868_1_388 P C A k ec47247_4868_1_263 ec47247_4868_1_250 Bool.false Bool.false (ec47247_4868_1_381 P C A k ec47247_4868_1_258 Bool.false (nat_lit 65535) (ec47247_4868_1_386 P C A k (ec47247_4868_1_106 P) (ec47247_4868_1_112 P) ec47247_4868_1_211 ec47247_4868_1_207 (ec47247_4868_1_379 P C A k ec47247_4868_1_123 (ec47247_4868_1_106 P) (ec47247_4868_1_371 P C A k) (ec47247_4868_1_392 P C A k)) (ec47247_4868_1_376 P C A k ec47247_4868_1_115 (ec47247_4868_1_112 P) (ec47247_4868_1_369 P C A k) (ec47247_4868_1_394 P C A k)) (ec47247_4868_1_107 P).2)) (ec47247_4868_1_381 P C A k ec47247_4868_1_247 Bool.false (nat_lit 65535) (ec47247_4868_1_386 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4868_1_25 P)) (ec47247_4868_1_106 P) ec47247_4868_1_171 ec47247_4868_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_4868_1_375 P C A k) (ec47247_4868_1_25 P) ec47247_4868_1_171 (ec47247_4868_1_390 P C A k (nat_lit 360) (ec47247_4868_1_409 P C A k))) (ec47247_4868_1_376 P C A k ec47247_4868_1_123 (ec47247_4868_1_106 P) (ec47247_4868_1_371 P C A k) (ec47247_4868_1_392 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_4868_1_106 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_4868_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_4868_1_75 Bool.false (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 360)))))))))

omit hL in
theorem ec47247_4868_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4868_1_375 P C A k) (Nat.add ec47247_4868_1_287 ec47247_4868_1_288) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_418 P C A k (ec47247_4868_1_388 P C A k ec47247_4868_1_231 ec47247_4868_1_279 Bool.false Bool.false (ec47247_4868_1_381 P C A k ec47247_4868_1_230 Bool.false (nat_lit 12421045361049599) (ec47247_4868_1_386 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4868_1_29) ec47247_4868_1_20 ec47247_4868_1_174 ec47247_4868_1_170 (ec47247_4868_1_389 P C A k ec47247_4868_1_29 ec47247_4868_1_173 (nat_lit 6) (ec47247_4868_1_379 P C A k ec47247_4868_1_70 ec47247_4868_1_29 (ec47247_4868_1_229 P) (ec47247_4868_1_405 P C A k))) (ec47247_4868_1_376 P C A k ec47247_4868_1_68 ec47247_4868_1_20 (ec47247_4868_1_220 P) (ec47247_4868_1_406 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))) (ec47247_4868_1_388 P C A k ec47247_4868_1_228 ec47247_4868_1_265 Bool.false Bool.false (ec47247_4868_1_381 P C A k ec47247_4868_1_226 Bool.false (nat_lit 291118250649599) (ec47247_4868_1_383 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_4868_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_4868_1_29) ec47247_4868_1_156 ec47247_4868_1_177 (ec47247_4868_1_389 P C A k ec47247_4868_1_82 ec47247_4868_1_151 (nat_lit 594) (ec47247_4868_1_414 P C A k)) (ec47247_4868_1_382 P C A k ec47247_4868_1_29 ec47247_4868_1_172 (nat_lit 256) (ec47247_4868_1_376 P C A k ec47247_4868_1_70 ec47247_4868_1_29 (ec47247_4868_1_229 P) (ec47247_4868_1_405 P C A k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)) (ec47247_4868_1_381 P C A k ec47247_4868_1_264 Bool.false (nat_lit 12421045361049599) (ec47247_4868_1_383 P C A k ec47247_4868_1_93 (ec47247_4868_1_47 P) ec47247_4868_1_212 ec47247_4868_1_216 (ec47247_4868_1_379 P C A k ec47247_4868_1_133 ec47247_4868_1_93 (ec47247_4868_1_372 P C A k) (ec47247_4868_1_391 P C A k)) (ec47247_4868_1_376 P C A k ec47247_4868_1_135 (ec47247_4868_1_47 P) (ec47247_4868_1_373 P C A k) (ec47247_4868_1_378 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec47247_4868_1_90 (ec47247_4868_1_37 P) (ec47247_4868_1_94 P) ec47247_4868_1_298)))))

omit hL in
theorem ec47247_4868_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4868_1_375 P C A k) ec47247_4868_1_297 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4868_1_375 P C A k) (Nat.add ec47247_4868_1_295 ec47247_4868_1_297) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_388 P C A k ec47247_4868_1_295 ec47247_4868_1_297 Bool.false Bool.true (ec47247_4868_1_420 P C A k)

omit hL in
theorem ec47247_4868_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_92 (ec47247_4868_1_364 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_400 P C A k

omit hL in
theorem ec47247_4868_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_77 (ec47247_4868_1_266 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_404 P C A k

omit hL in
theorem ec47247_4868_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_88 (ec47247_4868_1_275 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_402 P C A k

omit hL in
theorem ec47247_4868_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_123 (ec47247_4868_1_371 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_393 P C A k

omit hL in
theorem ec47247_4868_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_4868_1_44) (Nat.mul (nat_lit 1048576) ec47247_4868_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_416 P C A k

omit hL in
theorem ec47247_4868_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4868_1_137 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_376 P C A k

omit hL in
theorem ec47247_4868_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_59 (ec47247_4868_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_410 P C A k

omit hL in
theorem ec47247_4868_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_115 (ec47247_4868_1_369 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_395 P C A k

omit hL in
theorem ec47247_4868_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_83 (ec47247_4868_1_267 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_403 P C A k

omit hL in
theorem ec47247_4868_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), Not (ec47247_4868_1_1 (ec47247_4868_1_362 P C A k) (ec47247_4868_1_126 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (h : Not (ec47247_4868_1_1 (ec47247_4868_1_362 P C A k) (ec47247_4868_1_126 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) (Nat.add ec47247_4868_1_299 ec47247_4868_1_300) (ec47247_4868_1_424 P C A k ec47247_4868_1_299 ec47247_4868_1_300 Bool.true Bool.true (ec47247_4868_1_424 P C A k ec47247_4868_1_294 ec47247_4868_1_296 Bool.true Bool.false (ec47247_4868_1_424 P C A k ec47247_4868_1_280 ec47247_4868_1_286 Bool.true Bool.false (ec47247_4868_1_424 P C A k ec47247_4868_1_246 ec47247_4868_1_255 Bool.false Bool.true (ec47247_4868_1_436 P C A k (ec47247_4868_1_430 P C A k) (ec47247_4868_1_104 P) ec47247_4868_1_187 ec47247_4868_1_188 (ec47247_4868_1_435 P C A k ec47247_4868_1_91 (ec47247_4868_1_430 P C A k) (ec47247_4868_1_281 P) (ec47247_4868_1_422 P C A k)) (ec47247_4868_1_429 P C A k ec47247_4868_1_92 (ec47247_4868_1_104 P) (ec47247_4868_1_364 P C A k) (ec47247_4868_1_399 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_4868_1_426 P C A k) (ec47247_4868_1_99 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.small P C (ec47247_4868_1_111 P) A k) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_4868_1_126 P) (ec47247_4868_1_426 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_4868_1_126 P) (ec47247_4868_1_128 P)) (ec47247_4868_1_443 P C A k h)))) (ec47247_4868_1_424 P C A k ec47247_4868_1_159 ec47247_4868_1_221 Bool.true Bool.true (ec47247_4868_1_431 P C A k ec47247_4868_1_154 Bool.true (nat_lit 170078398252352511) (ec47247_4868_1_440 P C A k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4868_1_44 (nat_lit 0) ec47247_4868_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_4868_1_375 P C A k)) (ec47247_4868_1_415 P C A k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec47247_4868_1_431 P C A k ec47247_4868_1_218 Bool.true (nat_lit 2474505130521599) (ec47247_4868_1_440 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_4868_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_4868_1_82) ec47247_4868_1_149 ec47247_4868_1_155 (ec47247_4868_1_439 P C A k ec47247_4868_1_44 ec47247_4868_1_146 (nat_lit 69) (ec47247_4868_1_435 P C A k (nat_lit 1) ec47247_4868_1_44 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2517562171872202760)) (ec47247_4868_1_413 P C A k))) (ec47247_4868_1_382 P C A k ec47247_4868_1_82 ec47247_4868_1_152 (nat_lit 100) (ec47247_4868_1_429 P C A k ec47247_4868_1_7 ec47247_4868_1_82 ec47247_4868_1_65 (ec47247_4868_1_412 P C A k))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))) (ec47247_4868_1_424 P C A k ec47247_4868_1_225 ec47247_4868_1_276 Bool.false Bool.false (ec47247_4868_1_431 P C A k ec47247_4868_1_224 Bool.false (nat_lit 631767036) (ec47247_4868_1_436 P C A k (ec47247_4868_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4868_1_160 ec47247_4868_1_165 (ec47247_4868_1_435 P C A k ec47247_4868_1_49 (ec47247_4868_1_80 P) ec47247_4868_1_143 (ec47247_4868_1_432 P C A k)) (ec47247_4868_1_409 P C A k) (ec47247_4868_1_13 P).1)) (ec47247_4868_1_424 P C A k ec47247_4868_1_239 ec47247_4868_1_242 Bool.false Bool.false (ec47247_4868_1_431 P C A k ec47247_4868_1_235 Bool.false (nat_lit 41403484536831) (ec47247_4868_1_441 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_4868_1_34 P)) (ec47247_4868_1_84 P) ec47247_4868_1_182 ec47247_4868_1_175 (ec47247_4868_1_439 P C A k (ec47247_4868_1_34 P) ec47247_4868_1_180 (nat_lit 300) (ec47247_4868_1_435 P C A k ec47247_4868_1_77 (ec47247_4868_1_34 P) (ec47247_4868_1_266 P) (ec47247_4868_1_438 P C A k))) (ec47247_4868_1_429 P C A k ec47247_4868_1_71 (ec47247_4868_1_84 P) (ec47247_4868_1_244 P) (ec47247_4868_1_423 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_4868_1_16 P) ec47247_4868_1_39 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec47247_4868_1_431 P C A k ec47247_4868_1_241 Bool.false (nat_lit 65535) (ec47247_4868_1_441 P C A k (ec47247_4868_1_96 P) (ec47247_4868_1_105 P) ec47247_4868_1_185 ec47247_4868_1_181 (ec47247_4868_1_435 P C A k ec47247_4868_1_88 (ec47247_4868_1_96 P) (ec47247_4868_1_275 P) (ec47247_4868_1_401 P C A k)) (ec47247_4868_1_429 P C A k ec47247_4868_1_83 (ec47247_4868_1_105 P) (ec47247_4868_1_267 P) (ec47247_4868_1_425 P C A k)) (ec47247_4868_1_97 P).2))))) (ec47247_4868_1_419 P C A k)) (ec47247_4868_1_421 P C A k (ec47247_4868_1_424 P C A k ec47247_4868_1_292 ec47247_4868_1_293 Bool.true Bool.true (ec47247_4868_1_424 P C A k ec47247_4868_1_252 ec47247_4868_1_284 Bool.false Bool.true (ec47247_4868_1_431 P C A k ec47247_4868_1_251 Bool.false (nat_lit 65535) (ec47247_4868_1_436 P C A k (ec47247_4868_1_105 P) (ec47247_4868_1_27 P) ec47247_4868_1_183 ec47247_4868_1_208 (ec47247_4868_1_435 P C A k ec47247_4868_1_83 (ec47247_4868_1_105 P) (ec47247_4868_1_267 P) (ec47247_4868_1_425 P C A k)) (ec47247_4868_1_429 P C A k ec47247_4868_1_122 (ec47247_4868_1_27 P) (ec47247_4868_1_434 P C A k) (ec47247_4868_1_427 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_4868_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_4868_1_17 P) (ec47247_4868_1_101 P)))) (ec47247_4868_1_424 P C A k ec47247_4868_1_248 ec47247_4868_1_261 Bool.true Bool.true (ec47247_4868_1_440 P C A k (ec47247_4868_1_134 P) (ec47247_4868_1_430 P C A k) ec47247_4868_1_194 ec47247_4868_1_186 (ec47247_4868_1_435 P C A k ec47247_4868_1_103 (ec47247_4868_1_134 P) (ec47247_4868_1_366 P C A k) (ec47247_4868_1_397 P C A k)) (ec47247_4868_1_429 P C A k ec47247_4868_1_91 (ec47247_4868_1_430 P C A k) (ec47247_4868_1_281 P) (ec47247_4868_1_422 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec47247_4868_1_126 P) (ec47247_4868_1_426 P C A k) (ec47247_4868_1_443 P C A k h) (ec47247_4868_1_128 P))) (ec47247_4868_1_431 P C A k ec47247_4868_1_260 Bool.true (nat_lit 631767036) (ec47247_4868_1_440 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_4868_1_84 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4868_1_80 P) ec47247_4868_1_54) ec47247_4868_1_178 ec47247_4868_1_219 (ec47247_4868_1_439 P C A k (ec47247_4868_1_84 P) ec47247_4868_1_176 (nat_lit 65536) (ec47247_4868_1_435 P C A k ec47247_4868_1_71 (ec47247_4868_1_84 P) (ec47247_4868_1_244 P) (ec47247_4868_1_423 P C A k))) (ec47247_4868_1_442 P C A k (ec47247_4868_1_80 P) ec47247_4868_1_54 ec47247_4868_1_161 ec47247_4868_1_150 (ec47247_4868_1_429 P C A k ec47247_4868_1_49 (ec47247_4868_1_80 P) ec47247_4868_1_143 (ec47247_4868_1_432 P C A k)) (ec47247_4868_1_428 P C A k)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_4868_1_80 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_4868_1_16 P) ec47247_4868_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1))))) (ec47247_4868_1_424 P C A k ec47247_4868_1_256 ec47247_4868_1_291 Bool.false Bool.true (ec47247_4868_1_431 P C A k ec47247_4868_1_254 Bool.false (nat_lit 12421045361049599) (ec47247_4868_1_436 P C A k (ec47247_4868_1_47 P) (ec47247_4868_1_34 P) ec47247_4868_1_217 ec47247_4868_1_179 (ec47247_4868_1_435 P C A k ec47247_4868_1_135 (ec47247_4868_1_47 P) (ec47247_4868_1_373 P C A k) (ec47247_4868_1_378 P C A k)) (ec47247_4868_1_429 P C A k ec47247_4868_1_77 (ec47247_4868_1_34 P) (ec47247_4868_1_266 P) (ec47247_4868_1_438 P C A k)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_4868_1_37 P) (ec47247_4868_1_16 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4868_1_90 (ec47247_4868_1_37 P) ec47247_4868_1_298 (ec47247_4868_1_94 P))))) (ec47247_4868_1_424 P C A k ec47247_4868_1_274 ec47247_4868_1_268 Bool.false Bool.true (ec47247_4868_1_431 P C A k ec47247_4868_1_273 Bool.false (nat_lit 65535) (ec47247_4868_1_441 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4868_1_112 P) (ec47247_4868_1_27 P)) (ec47247_4868_1_132 P) ec47247_4868_1_257 ec47247_4868_1_201 (ec47247_4868_1_387 P C A k (ec47247_4868_1_112 P) (ec47247_4868_1_27 P) ec47247_4868_1_205 ec47247_4868_1_209 (ec47247_4868_1_435 P C A k ec47247_4868_1_115 (ec47247_4868_1_112 P) (ec47247_4868_1_369 P C A k) (ec47247_4868_1_394 P C A k)) (ec47247_4868_1_435 P C A k ec47247_4868_1_122 (ec47247_4868_1_27 P) (ec47247_4868_1_434 P C A k) (ec47247_4868_1_427 P C A k))) (ec47247_4868_1_429 P C A k ec47247_4868_1_113 (ec47247_4868_1_132 P) (ec47247_4868_1_433 P C A k) (ec47247_4868_1_437 P C A k)) ((ec47247_4868_1_114 P).2.2.2.2.2.2.2.2.2.2.1 (ec47247_4868_1_234 P)))) (ec47247_4868_1_440 P C A k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_4868_1_132 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4868_1_125 P) ec47247_4868_1_54) ec47247_4868_1_204 ec47247_4868_1_233 (ec47247_4868_1_439 P C A k (ec47247_4868_1_132 P) ec47247_4868_1_203 (nat_lit 65536) (ec47247_4868_1_435 P C A k ec47247_4868_1_113 (ec47247_4868_1_132 P) (ec47247_4868_1_433 P C A k) (ec47247_4868_1_437 P C A k))) (ec47247_4868_1_442 P C A k (ec47247_4868_1_125 P) ec47247_4868_1_54 ec47247_4868_1_199 ec47247_4868_1_150 (ec47247_4868_1_429 P C A k ec47247_4868_1_110 (ec47247_4868_1_125 P) (ec47247_4868_1_367 P C A k) (ec47247_4868_1_396 P C A k)) (ec47247_4868_1_428 P C A k)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_4868_1_125 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_4868_1_125 P) (ec47247_4868_1_234 P))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_4868_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), ec47247_4868_1_1 (ec47247_4868_1_362 P C A k) (ec47247_4868_1_126 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ @Classical.byContradiction (ec47247_4868_1_1 (ec47247_4868_1_362 P C A k) (ec47247_4868_1_126 P)) (ec47247_4868_1_444 P C A k)

omit hL in
theorem ec47247_4868_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_4868_1_81 P) (@OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing i (ec47247_4868_1_361 P C A k)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ @ec47247_4868_1_355 P i (ec47247_4868_1_361 P C A k) (ec47247_4868_1_148 P) (ec47247_4868_1_445 P C A k)

omit hL in
theorem ec47247_4868_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (fun (i_1 : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L i_1) (ec47247_4868_1_359 P i (ec47247_4868_1_361 P C A k))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ @ec47247_4868_1_342 P L hL (ec47247_4868_1_359 P i (ec47247_4868_1_361 P C A k)) (ec47247_4868_1_446 P C A i k)

omit hL in
theorem ec47247_4868_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_330 P L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ ec47247_4868_1_328 P L (ec47247_4868_1_343 P C L A (ec47247_4868_1_353 P C L A i k))) (fun (i_1 : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ ec47247_4868_1_120 P (ec47247_4868_1_328 P L (ec47247_4868_1_343 P C L A (ec47247_4868_1_448 P C L A k i_1))) (ec47247_4868_1_359 P i (ec47247_4868_1_360 P C A (ec47247_4868_1_350 P C L A (ec47247_4868_1_448 P C L A k i_1))))) (ec47247_4868_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ @id.{0} (@OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_330 P L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ ec47247_4868_1_328 P L (ec47247_4868_1_343 P C L A (ec47247_4868_1_353 P C L A i k))) (fun (i_1 : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ ec47247_4868_1_120 P (ec47247_4868_1_328 P L (ec47247_4868_1_343 P C L A (ec47247_4868_1_448 P C L A k i_1))) (ec47247_4868_1_359 P i (ec47247_4868_1_360 P C A (ec47247_4868_1_350 P C L A (ec47247_4868_1_448 P C L A k i_1))))) (ec47247_4868_1_153 P)) (ec47247_4868_1_447 P C L hL A i k)

omit hL in
theorem ec47247_4868_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.ABC.Transport.Match (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instFintypeProd.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_23 P L) (ec47247_4868_1_118 P C A)) (ec47247_4868_1_214 P C L A) (ec47247_4868_1_358 P C L A i) (ec47247_4868_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @ec47247_4868_1_352 P C L A (ec47247_4868_1_358 P C L A i) (ec47247_4868_1_449 P C L hL A i)

omit hL in
theorem ec47247_4868_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int), And (ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (And (ec47247_4868_1_329 P j t) (ec47247_4868_1_333 P a (ec47247_4868_1_332 P i t))) → And (ec47247_4868_1_470 P C L A (ec47247_4868_1_478 P C L A a) (ec47247_4868_1_153 P)) (ec47247_4868_1_471 P C L A j (ec47247_4868_1_478 P C L A a) (ec47247_4868_1_237 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hj : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (h : And (ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (And (ec47247_4868_1_329 P j t) (ec47247_4868_1_333 P a (ec47247_4868_1_332 P i t)))) ↦ @And.casesOn.{0} (ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (And (ec47247_4868_1_452 P j t) (ec47247_4868_1_333 P a (ec47247_4868_1_463 P i t))) (fun (x : And (ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (And (ec47247_4868_1_452 P j t) (ec47247_4868_1_333 P a (ec47247_4868_1_463 P i t)))) ↦ And (ec47247_4868_1_470 P C L A (ec47247_4868_1_478 P C L A a) (ec47247_4868_1_153 P)) (ec47247_4868_1_471 P C L A j (ec47247_4868_1_478 P C L A a) (ec47247_4868_1_237 P))) h fun (ht : ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (right : And (ec47247_4868_1_452 P j t) (ec47247_4868_1_333 P a (ec47247_4868_1_463 P i t))) ↦ @And.casesOn.{0} (ec47247_4868_1_481 P j t) (ec47247_4868_1_333 P a (ec47247_4868_1_490 P i t)) (fun (x : And (ec47247_4868_1_481 P j t) (ec47247_4868_1_333 P a (ec47247_4868_1_490 P i t))) ↦ And (ec47247_4868_1_498 P C L A (ec47247_4868_1_504 P C L A a) (ec47247_4868_1_153 P)) (ec47247_4868_1_499 P C L A j (ec47247_4868_1_504 P C L A a) (ec47247_4868_1_237 P))) right fun (hd : ec47247_4868_1_481 P j t) (right : ec47247_4868_1_333 P a (ec47247_4868_1_490 P i t)) ↦ @Eq.ndrec.{0, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_516 P i t) (fun (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ And (ec47247_4868_1_520 P C L A (ec47247_4868_1_529 P C L A a) (ec47247_4868_1_153 P)) (ec47247_4868_1_525 P C L A j (ec47247_4868_1_529 P C L A a) (ec47247_4868_1_237 P))) (@And.intro (ec47247_4868_1_520 P C L A (ec47247_4868_1_527 P C L A i t) (ec47247_4868_1_153 P)) (ec47247_4868_1_525 P C L A j (ec47247_4868_1_527 P C L A i t) (ec47247_4868_1_237 P)) (@ec47247_4868_1_352 P C L A (ec47247_4868_1_527 P C L A i t) fun (x : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ @ec47247_4868_1_342 P L hL (ec47247_4868_1_516 P i t) (@ec47247_4868_1_355 P i t (ec47247_4868_1_148 P) ht)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.IdentityTransport.rematch P (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (ec47247_4868_1_206 P C L A) C j (ec47247_4868_1_214 P C L A) (ec47247_4868_1_526 P C L A i) (ec47247_4868_1_153 P) (ec47247_4868_1_153 P) (ec47247_4868_1_475 P i t) (ec47247_4868_1_450 P C L hL A i) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.IdentityTransport.batch P (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_330 P L) (ec47247_4868_1_517 P C A) C j (ec47247_4868_1_153 P) (ec47247_4868_1_526 P C L A i) (ec47247_4868_1_528 P C L A i t) fun (g : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @Eq.mpr.{0} (ec47247_4868_1_555 P C L A j i t g (ec47247_4868_1_153 P)) (ec47247_4868_1_553 P C L A j i t g (ec47247_4868_1_153 P)) (@id.{0} (@Eq.{1} Prop (ec47247_4868_1_555 P C L A j i t g (ec47247_4868_1_153 P)) (ec47247_4868_1_553 P C L A j i t g (ec47247_4868_1_153 P))) (@congrFun'.{1, 1} Real Prop (ec47247_4868_1_555 P C L A j i t g) (ec47247_4868_1_553 P C L A j i t g) (@congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (Real → Prop) (ec47247_4868_1_549 P C L A i t g) (ec47247_4868_1_551 P C L A i t g) (ec47247_4868_1_552 P C L A j i g) (@funext.{1, 1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (fun (x : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (fun (x : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_109 P (ec47247_4868_1_548 P L g (ec47247_4868_1_533 P i (ec47247_4868_1_535 P C A x))) (ec47247_4868_1_536 P i t)) (ec47247_4868_1_551 P C L A i t g) fun (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ @Eq.trans.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec47247_4868_1_109 P (ec47247_4868_1_558 P L g (ec47247_4868_1_562 P C A i k)) (ec47247_4868_1_559 P i t)) (ec47247_4868_1_558 P L g (ec47247_4868_1_564 P C A i t k)) (ec47247_4868_1_558 P L g (ec47247_4868_1_563 P C A i t k)) (@mul_assoc.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec47247_4868_1_79 P) (ec47247_4868_1_540 P L g) (ec47247_4868_1_562 P C A i k) (ec47247_4868_1_559 P i t)) (@congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec47247_4868_1_564 P C A i t k) (ec47247_4868_1_563 P C A i t k) (ec47247_4868_1_558 P L g) (@Eq.trans.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_120 P (ec47247_4868_1_562 P C A i k) (ec47247_4868_1_559 P i t)) (ec47247_4868_1_557 P i (ec47247_4868_1_565 P C A t k)) (ec47247_4868_1_563 P C A i t k) (@Eq.symm.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_566 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing i (@HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int (@Distrib.toAdd.{0} Int (@instDistribOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int (@CommRing.toCommSemiring.{0} Int Int.instCommRing))))) (ec47247_4868_1_560 P C A k) t)) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (ec47247_4868_1_48 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec47247_4868_1_32))) (ec47247_4868_1_566 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing i (ec47247_4868_1_560 P C A k)) (ec47247_4868_1_566 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing i t)) (@OAI.NumberTheory.ABC.Decoder.simple_add.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing i (ec47247_4868_1_560 P C A k) t)) (@congrArg.{1, 1} Int (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_565 P C A t k) (ec47247_4868_1_561 P C A t k) (ec47247_4868_1_557 P i) (@add_comm.{0} Int ec47247_4868_1_12 (ec47247_4868_1_560 P C A k) t)))))) (ec47247_4868_1_153 P))) (@Exists.casesOn.{1} (ec47247_4868_1_538 P C A Int) (ec47247_4868_1_556 P C L A j i t g) (fun (x : @Exists.{1} (ec47247_4868_1_538 P C A Int) (ec47247_4868_1_556 P C L A j i t g)) ↦ ec47247_4868_1_553 P C L A j i t g (ec47247_4868_1_153 P)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.helper P C (ec47247_4868_1_111 P) A j hj i (ec47247_4868_1_540 P L g) ec47247_4868_1_38 t (ec47247_4868_1_542 P C A) ht (@Eq.mpr.{0} (ec47247_4868_1_531 P j (@ec47247_4868_1_26 (@instHSub.{0} Int Int.instSub) ec47247_4868_1_38 t)) (ec47247_4868_1_531 P j (ec47247_4868_1_474 t)) (@id.{0} (@Eq.{1} Prop (ec47247_4868_1_531 P j (@ec47247_4868_1_26 (@instHSub.{0} Int Int.instSub) ec47247_4868_1_38 t)) (ec47247_4868_1_531 P j (ec47247_4868_1_474 t))) (@congrArg.{1, 1} Int Prop (@ec47247_4868_1_26 (@instHSub.{0} Int (@SubNegMonoid.toSub.{0} Int ec47247_4868_1_2)) (@ec47247_4868_1_11 (@Zero.toOfNat0.{0} Int (@AddZero.toZero.{0} Int (@AddZeroClass.toAddZero.{0} Int (@AddMonoid.toAddZeroClass.{0} Int (@SubNegMonoid.toAddMonoid.{0} Int ec47247_4868_1_2)))))) t) (ec47247_4868_1_474 t) (fun (_a : Int) ↦ ec47247_4868_1_531 P j _a) (@zero_sub.{0} Int ec47247_4868_1_2 t))) (@Eq.mpr.{0} (ec47247_4868_1_531 P j (ec47247_4868_1_474 t)) (ec47247_4868_1_530 P j t) (@id.{0} (@Eq.{1} Prop (ec47247_4868_1_531 P j (ec47247_4868_1_474 t)) (ec47247_4868_1_530 P j t)) (@congrArg.{1, 1} Prop Prop (ec47247_4868_1_530 P j (@Neg.neg.{0} Int (@InvolutiveNeg.toNeg.{0} Int (@HasDistribNeg.toInvolutiveNeg.{0} Int (@Semigroup.toMul.{0} Int Int.instSemigroup) ec47247_4868_1_60)) t)) (ec47247_4868_1_530 P j t) (fun (_a : Prop) ↦ _a) (@propext (ec47247_4868_1_530 P j (@Neg.neg.{0} Int (@InvolutiveNeg.toNeg.{0} Int (@HasDistribNeg.toInvolutiveNeg.{0} Int (@Semigroup.toMul.{0} Int Int.instSemigroup) ec47247_4868_1_60)) t)) (ec47247_4868_1_530 P j t) (@dvd_neg.{0} Int Int.instSemigroup ec47247_4868_1_60 (ec47247_4868_1_42 P j) t)))) hd)) (@Or.inr (ec47247_4868_1_541 P C A (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.mat P C (ec47247_4868_1_111 P) A ec47247_4868_1_38)) (And (@Eq.{1} Int ec47247_4868_1_38 ec47247_4868_1_38) (ec47247_4868_1_541 P C A (ec47247_4868_1_542 P C A))) (@And.intro (@Eq.{1} Int ec47247_4868_1_38 ec47247_4868_1_38) (ec47247_4868_1_541 P C A (ec47247_4868_1_542 P C A)) (@rfl.{1} Int ec47247_4868_1_38) (@rfl.{1} (ec47247_4868_1_538 P C A Int) (ec47247_4868_1_542 P C A))))) fun (R : ec47247_4868_1_538 P C A Int) (h : And (ec47247_4868_1_554 P C L A j i t g R (ec47247_4868_1_153 P)) (ec47247_4868_1_545 P C A j (ec47247_4868_1_544 P C A j R) (ec47247_4868_1_546 P C A j))) ↦ @And.casesOn.{0} (ec47247_4868_1_554 P C L A j i t g R (ec47247_4868_1_153 P)) (ec47247_4868_1_545 P C A j (ec47247_4868_1_571 P C A j R) (ec47247_4868_1_570 P C A j)) (fun (x : And (ec47247_4868_1_554 P C L A j i t g R (ec47247_4868_1_153 P)) (ec47247_4868_1_545 P C A j (ec47247_4868_1_571 P C A j R) (ec47247_4868_1_570 P C A j))) ↦ ec47247_4868_1_553 P C L A j i t g (ec47247_4868_1_153 P)) h fun (good : ec47247_4868_1_554 P C L A j i t g R (ec47247_4868_1_153 P)) (congr : ec47247_4868_1_545 P C A j (ec47247_4868_1_571 P C A j R) (ec47247_4868_1_570 P C A j)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.IdentityTransport.mk P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_517 P C A) C j (ec47247_4868_1_550 P C L A i g) (ec47247_4868_1_551 P C L A i t g) (ec47247_4868_1_153 P) (ec47247_4868_1_572 P C A) R good (@Eq.trans.{1} (ec47247_4868_1_538 P C A (ZMod (ec47247_4868_1_573 P C j))) (ec47247_4868_1_571 P C A j R) (ec47247_4868_1_570 P C A j) (@OfNat.ofNat.{0} (ec47247_4868_1_538 P C A (ZMod (ec47247_4868_1_573 P C j))) (nat_lit 1) (@One.toOfNat1.{0} (ec47247_4868_1_538 P C A (ZMod (ec47247_4868_1_573 P C j))) (@ec47247_4868_1_121 P C A (ZMod (ec47247_4868_1_573 P C j)) (ec47247_4868_1_572 P C A) (@MulZeroClass.toZero.{0} (ZMod (ec47247_4868_1_573 P C j)) (@instMulZeroClassOfSemiring.{0} (ZMod (ec47247_4868_1_573 P C j)) (@CommSemiring.toSemiring.{0} (ZMod (ec47247_4868_1_573 P C j)) (@CommRing.toCommSemiring.{0} (ZMod (ec47247_4868_1_573 P C j)) (ec47247_4868_1_574 P C j))))) (@AddMonoidWithOne.toOne.{0} (ZMod (ec47247_4868_1_573 P C j)) (@AddGroupWithOne.toAddMonoidWithOne.{0} (ZMod (ec47247_4868_1_573 P C j)) (@Ring.toAddGroupWithOne.{0} (ZMod (ec47247_4868_1_573 P C j)) (@CommRing.toRing.{0} (ZMod (ec47247_4868_1_573 P C j)) (ec47247_4868_1_574 P C j)))))))) congr (@OAI.NumberTheory.ABC.Transport.red_one (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_573 P C j) (ec47247_4868_1_572 P C A))))))) a (@Eq.symm.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) a (ec47247_4868_1_516 P i t) right)

omit hL in
theorem ec47247_4868_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), (@Exists.{1} Int fun (t : Int) ↦ And (ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (And (ec47247_4868_1_304 P j t) (ec47247_4868_1_303 P a (ec47247_4868_1_31 P i t)))) → And (ec47247_4868_1_347 P C L A (ec47247_4868_1_576 P C L A a) (ec47247_4868_1_153 P)) (ec47247_4868_1_356 P C L A j (ec47247_4868_1_576 P C L A a) (ec47247_4868_1_237 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hj : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (h : @Exists.{1} Int fun (t : Int) ↦ And (ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (And (ec47247_4868_1_304 P j t) (ec47247_4868_1_303 P a (ec47247_4868_1_31 P i t)))) ↦ @Exists.casesOn.{1} Int (ec47247_4868_1_357 P j a i) (fun (x : @Exists.{1} Int (ec47247_4868_1_357 P j a i)) ↦ And (ec47247_4868_1_347 P C L A (ec47247_4868_1_576 P C L A a) (ec47247_4868_1_153 P)) (ec47247_4868_1_356 P C L A j (ec47247_4868_1_576 P C L A a) (ec47247_4868_1_237 P))) h (ec47247_4868_1_575 P C L hL A j hj a i)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Repair by one letter. -/
lemma letter_p0 {j : Label P} (hj : j ≠ P.star) :
    ∀ a ∈ alphabet P.s (P.prime j) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat Real (nat_lit 360) (@instOfNatAtLeastTwo Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))),
      Match (fun b : (Prod (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) A)) => b.1.val) (fun b => b.1.val * a) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) ∧
      IdentityTransport C j (fun b : (Prod (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) A)) => b.1.val) (fun b => b.1.val * a)
        ((@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) + 2 * (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) := by
  exact (fun (a : @OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (a_1 : ec47247_4868_1_136 P j a) ↦ @Exists.casesOn (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (fun (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Exists Int fun (t : Int) ↦ And (ec47247_4868_1_1 (ec47247_4868_1_30 (ec47247_4868_1_14 t)) (ec47247_4868_1_85 P)) (And (ec47247_4868_1_304 P j t) (ec47247_4868_1_303 P a (ec47247_4868_1_31 P i t)))) (fun (x : ec47247_4868_1_136 P j a) ↦ And (ec47247_4868_1_320 P C L A (ec47247_4868_1_578 P C L A a) (ec47247_4868_1_153 P)) (ec47247_4868_1_326 P C L A j (ec47247_4868_1_578 P C L A a) (ec47247_4868_1_237 P))) a_1 (ec47247_4868_1_577 P C L hL A j hj a))

omit hL in
@[reducible] noncomputable def ec47247_6126_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_139

omit hL in
@[reducible] noncomputable def ec47247_6126_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_130

omit hL in
@[reducible] noncomputable def ec47247_6126_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_139

omit hL in
@[reducible] noncomputable def ec47247_6126_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_130

omit hL in
@[reducible] noncomputable def ec47247_6126_1_196 :
    Nat :=
  ec47247_6126_1_181 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_205 :
    Nat :=
  ec47247_6126_1_189 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_229 :
    Nat :=
  ec47247_6126_1_175 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_264 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_245

omit hL in
@[reducible] noncomputable def ec47247_6126_1_265 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_245

omit hL in
@[reducible] noncomputable def ec47247_6126_1_295 :
    Nat :=
  ec47247_6126_1_181 ec47247_6126_1_66

omit hL in
@[reducible] noncomputable def ec47247_6126_1_317 :
    Nat :=
  ec47247_6126_1_189 ec47247_6126_1_36

omit hL in
@[reducible] noncomputable def ec47247_6126_1_318 :
    Nat :=
  ec47247_6126_1_179 ec47247_6126_1_36

omit hL in
@[reducible] noncomputable def ec47247_6126_1_337 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_196

omit hL in
@[reducible] noncomputable def ec47247_6126_1_361 :
    Nat :=
  ec47247_6126_1_265 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_363 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_205

omit hL in
@[reducible] noncomputable def ec47247_6126_1_370 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6126_1_229

omit hL in
@[reducible] noncomputable def ec47247_6126_1_375 :
    Nat :=
  ec47247_6126_1_264 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_412 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_317

omit hL in
@[reducible] noncomputable def ec47247_6126_1_413 :
    Nat :=
  ec47247_6126_1_265 ec47247_6126_1_39

omit hL in
@[reducible] noncomputable def ec47247_6126_1_414 :
    Nat :=
  ec47247_6126_1_264 ec47247_6126_1_39

omit hL in
@[reducible] noncomputable def ec47247_6126_1_452 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_295

omit hL in
@[reducible] noncomputable def ec47247_6126_1_497 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_375

omit hL in
@[reducible] noncomputable def ec47247_6126_1_507 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec47247_6126_1_337

omit hL in
@[reducible] noncomputable def ec47247_6126_1_527 :
    Nat :=
  ec47247_6126_1_264 ec47247_6126_1_153

omit hL in
@[reducible] noncomputable def ec47247_6126_1_528 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_414

omit hL in
@[reducible] noncomputable def ec47247_6126_1_589 :
    Nat :=
  Nat.mul (nat_lit 20) ec47247_6126_1_413

omit hL in
@[reducible] noncomputable def ec47247_6126_1_646 :
    Nat :=
  ec47247_6126_1_80 ec47247_6126_1_528

omit hL in
@[reducible] noncomputable def ec47247_6126_1_699 :
    Nat :=
  Nat.add ec47247_6126_1_318 ec47247_6126_1_363

omit hL in
@[reducible] noncomputable def ec47247_6126_1_746 :
    Nat :=
  Nat.add ec47247_6126_1_370 ec47247_6126_1_452

omit hL in
@[reducible] noncomputable def ec47247_6126_1_783 :
    Nat :=
  Nat.add ec47247_6126_1_361 ec47247_6126_1_589

omit hL in
@[reducible] noncomputable def ec47247_6126_1_860 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_825

omit hL in
@[reducible] noncomputable def ec47247_6126_1_861 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_825

omit hL in
@[reducible] noncomputable def ec47247_6126_1_874 :
    Nat :=
  ec47247_6126_1_861 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_878 :
    Nat :=
  ec47247_6126_1_860 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_903 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_5

omit hL in
@[reducible] noncomputable def ec47247_6126_1_904 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_6126_1_878

omit hL in
@[reducible] noncomputable def ec47247_6126_1_934 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_5

omit hL in
@[reducible] noncomputable def ec47247_6126_1_957 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_934

omit hL in
@[reducible] noncomputable def ec47247_6126_1_971 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_112

omit hL in
@[reducible] noncomputable def ec47247_6126_1_974 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6126_1_903

omit hL in
@[reducible] noncomputable def ec47247_6126_1_975 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_112

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1012 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_211

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1018 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_211

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1037 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13114898)) ec47247_6126_1_957

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1048 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_357

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1050 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_6126_1_1012

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1051 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_357

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1053 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_1018

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1064 :
    Nat :=
  Nat.mul (nat_lit 3) ec47247_6126_1_1012

omit hL in
theorem ec47247_6126_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_986 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_986 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_986 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_986 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_986 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_986 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_986 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_986 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_986 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_986 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_986 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_986 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1096 :
    Nat :=
  Nat.add ec47247_6126_1_783 ec47247_6126_1_527

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1117 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6126_1_1051

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1121 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_440

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1129 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_440

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1149 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_521

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1154 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_521

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1188 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_602

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1224 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_602

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1240 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_685

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1241 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_685

omit hL in
theorem ec47247_6126_1_1267 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098 ec47247_6126_1_139 ec47247_6126_1_1098 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098

omit hL in
theorem ec47247_6126_1_1276 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_139 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098

omit hL in
theorem ec47247_6126_1_1279 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_139 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1283 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_702

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1303 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6126_1_1241

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1311 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_702

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1316 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_1240

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1326 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_761

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1347 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_761

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1370 :
    Nat :=
  ec47247_6126_1_861 ec47247_6126_1_782

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1386 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_1326

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1391 :
    Nat :=
  ec47247_6126_1_860 ec47247_6126_1_782

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1456 :
    Nat :=
  Nat.add ec47247_6126_1_646 ec47247_6126_1_1096

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1676 :
    Nat :=
  Nat.add ec47247_6126_1_974 ec47247_6126_1_1053

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1694 :
    Nat :=
  Nat.add ec47247_6126_1_1012 ec47247_6126_1_1048

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1702 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 190070)) ec47247_6126_1_1676

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1706 :
    Nat :=
  Nat.add ec47247_6126_1_975 ec47247_6126_1_1149

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1711 :
    Nat :=
  ec47247_6126_1_22 ec47247_6126_1_1694

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1727 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_1706

omit hL in
theorem ec47247_6126_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_245 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P)

omit hL in
theorem ec47247_6126_1_1735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_245 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P)

omit hL in
theorem ec47247_6126_1_1736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) ec47247_6126_1_245 (ec47247_6126_1_1670 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1737 :
    Nat :=
  Nat.add ec47247_6126_1_1347 ec47247_6126_1_874

omit hL in
theorem ec47247_6126_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1740 :
    Nat :=
  Nat.add ec47247_6126_1_1117 ec47247_6126_1_1121

omit hL in
theorem ec47247_6126_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1733 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1733 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1733 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1733 P)

omit hL in
theorem ec47247_6126_1_1742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1733 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_1733 P)

omit hL in
theorem ec47247_6126_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1733 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1733 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1733 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_1733 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1767 :
    Nat :=
  ec47247_6126_1_28 ec47247_6126_1_1737

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1772 :
    Nat :=
  Nat.add ec47247_6126_1_904 ec47247_6126_1_1370

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1786 :
    Nat :=
  Nat.add ec47247_6126_1_1050 ec47247_6126_1_1316

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1789 :
    Nat :=
  Nat.add ec47247_6126_1_1311 ec47247_6126_1_1064

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1796 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_1772

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1801 :
    Nat :=
  Nat.add ec47247_6126_1_1303 ec47247_6126_1_1129

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1807 :
    Nat :=
  ec47247_6126_1_21 ec47247_6126_1_1786

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1820 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_1801

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1824 :
    Nat :=
  Nat.add ec47247_6126_1_1154 ec47247_6126_1_1326

omit hL in
theorem ec47247_6126_1_1835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_6126_1_964 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6126_1_964 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_6126_1_771 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_6126_1_720 Bool.false (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 360))))

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1841 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_1824

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1851 :
    Nat :=
  Nat.add ec47247_6126_1_1224 ec47247_6126_1_1386

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1876 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_1851

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1890 :
    Nat :=
  Nat.add ec47247_6126_1_1391 ec47247_6126_1_1283

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1914 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_1890

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1959 :
    Nat :=
  Nat.add ec47247_6126_1_1037 ec47247_6126_1_1702

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1970 :
    Nat :=
  Nat.add ec47247_6126_1_1740 ec47247_6126_1_971

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1994 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_1970

omit hL in
theorem ec47247_6126_1_2001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P) ec47247_6126_1_130 (ec47247_6126_1_1961 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P)

omit hL in
theorem ec47247_6126_1_2003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_130 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P)

omit hL in
theorem ec47247_6126_1_2004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_130 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P)

omit hL in
theorem ec47247_6126_1_2056 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098 ec47247_6126_1_66 ec47247_6126_1_411 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098 ec47247_6126_1_66 ec47247_6126_1_739 ec47247_6126_1_411 ec47247_6126_1_1267

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2058 :
    Nat :=
  Nat.add ec47247_6126_1_1789 ec47247_6126_1_1188

omit hL in
theorem ec47247_6126_1_2072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2069 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2069 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2069 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2069 P)

omit hL in
theorem ec47247_6126_1_2074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2069 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2069 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2075 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_2058

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2163 :
    Nat :=
  Nat.add ec47247_6126_1_1711 ec47247_6126_1_1820

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2180 :
    Nat :=
  Nat.add ec47247_6126_1_1841 ec47247_6126_1_1767

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2184 :
    Nat :=
  Nat.add ec47247_6126_1_1876 ec47247_6126_1_1727

omit hL in
theorem ec47247_6126_1_2207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2205 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2205 P)

omit hL in
theorem ec47247_6126_1_2208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2205 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2205 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2205 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2205 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2234 :
    Nat :=
  Nat.add ec47247_6126_1_1807 ec47247_6126_1_1959

omit hL in
theorem ec47247_6126_1_2276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) ec47247_6126_1_153 ec47247_6126_1_1164 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1739 P ec47247_6126_1_153 (ec47247_6126_1_727 P) ec47247_6126_1_1164 (ec47247_6126_1_1736 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2295 :
    Nat :=
  Nat.add ec47247_6126_1_1914 ec47247_6126_1_2075

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2327 :
    Nat :=
  Nat.add ec47247_6126_1_1796 ec47247_6126_1_2184

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2339 :
    Nat :=
  Nat.add ec47247_6126_1_1994 ec47247_6126_1_2163

omit hL in
theorem ec47247_6126_1_2398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) ec47247_6126_1_39 ec47247_6126_1_582 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1739 P ec47247_6126_1_39 ec47247_6126_1_739 ec47247_6126_1_582 (ec47247_6126_1_2276 P)

omit hL in
theorem ec47247_6126_1_2399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P) ec47247_6126_1_36 (ec47247_6126_1_1599 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P) ec47247_6126_1_36 (ec47247_6126_1_1193 P) (ec47247_6126_1_1599 P) (ec47247_6126_1_2001 P)

omit hL in
theorem ec47247_6126_1_2402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193422396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193422396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193422396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_825 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)

omit hL in
theorem ec47247_6126_1_2404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193422396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193422396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193422396) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)

omit hL in
theorem ec47247_6126_1_2405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_825 (ec47247_6126_1_2367 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)

omit hL in
theorem ec47247_6126_1_2406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193422396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193422396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193422396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_825 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)

omit hL in
theorem ec47247_6126_1_2413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2410 P)

omit hL in
theorem ec47247_6126_1_2448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) ec47247_6126_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2410 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_739)) (Nat.mul n ec47247_6126_1_1012) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2414 P ec47247_6126_1_739 ec47247_6126_1_1012

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2453 :
    Nat :=
  Nat.add ec47247_6126_1_2180 ec47247_6126_1_2295

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2487 :
    Nat :=
  Nat.add ec47247_6126_1_2234 ec47247_6126_1_2327

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2569 :
    Nat :=
  Nat.add ec47247_6126_1_2339 ec47247_6126_1_2453

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

namespace Range

variable {P} {u : ℝ} (h : Range P u)
include h

omit h in
@[reducible] noncomputable def ec91734_3117_1_653 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639

omit h in
@[reducible] noncomputable def ec91734_3117_1_654 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639

omit h in
@[reducible] noncomputable def ec91734_3117_1_804 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_542

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


