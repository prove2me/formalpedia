-- Prove2me | Definitions.hex_7f.hex_84.Def_OAIQ844VE572
-- name    : OAIQ844VE572
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:25:38.716486+00:00
-- url     : https://prove2.me/theorems/7f849ea7-789e-5092-9377-a461ca983e98
-- title:
--   Definitions bundle OAIQ844VE572 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 343 declarations of OpenAI's Lean: 123 definitions and 220 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_809`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1248`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1291`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1295`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1337`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1385`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1389`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1403`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1416`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1439`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1451`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1466`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1480`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1484`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1526`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1529`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1533`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1578`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1580`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1608`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1614`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1626`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1639`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1647`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1650`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1657`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1677`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1679` and 83 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE563`, `OAIQ844VE564`, `OAIQ844VE565` and `OAIQ844VE566` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE577` and `OAIQ844VE578`.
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
import Definitions.hex_4d.hex_49.Def_OAIQ844VE564
import Definitions.hex_f2.hex_87.Def_OAIQ844VE565
import Definitions.hex_8a.hex_60.Def_OAIQ844VE566

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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
theorem ec85815_5526_1_2832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_178) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_178 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1075 P) (ec85815_5526_1_2811 P C i)

omit hf hc in
theorem ec85815_5526_1_2857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_511 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_84 (ec85815_5526_1_511 P) ec85815_5526_1_722 (ec85815_5526_1_2830 P C i)

omit hf hc in
theorem ec85815_5526_1_2858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 9) ec85815_5526_1_1058) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2064 P C i (nat_lit 9) (ec85815_5526_1_2832 P C i)

omit hf hc in
theorem ec85815_5526_1_2859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 399) ec85815_5526_1_1058) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2064 P C i (nat_lit 399) (ec85815_5526_1_2832 P C i)

omit hf hc in
theorem ec85815_5526_1_2860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 350) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 350) ec85815_5526_1_1072) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2036 P C i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1072 (nat_lit 350) (ec85815_5526_1_2831 P C i)

omit hf hc in
theorem ec85815_5526_1_2870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_37 ec85815_5526_1_519 ec85815_5526_1_331 (ec85815_5526_1_2855 P C i)

omit hf hc in
theorem ec85815_5526_1_2875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_64 P))) ec85815_5526_1_1079 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_2030 P C i) (ec85815_5526_1_64 P) ec85815_5526_1_1079 (ec85815_5526_1_2860 P C i)

omit hf hc in
theorem ec85815_5526_1_2876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1072 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1032 ec85815_5526_1_1072) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2034 P C i (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1032 ec85815_5526_1_1072 (ec85815_5526_1_2856 P C i)

omit hf hc in
theorem ec85815_5526_1_2877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) ec85815_5526_1_220 ec85815_5526_1_1015 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_511 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_1037 ec85815_5526_1_1015) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2041 P C i (ec85815_5526_1_511 P) ec85815_5526_1_220 ec85815_5526_1_1037 ec85815_5526_1_1015 (ec85815_5526_1_2857 P C i)

omit hf hc in
theorem ec85815_5526_1_2894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5526_1_519)) (Nat.mul (nat_lit 594) ec85815_5526_1_1021) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2033 P C i ec85815_5526_1_519 ec85815_5526_1_1021 (nat_lit 594) (ec85815_5526_1_2870 P C i)

omit hf hc in
theorem ec85815_5526_1_2897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) ec85815_5526_1_71 ec85815_5526_1_1335 → @Eq.{1} Real ec85815_5526_1_71 ec85815_5526_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1021 ec85815_5526_1_1335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i ec85815_5526_1_519 ec85815_5526_1_71 ec85815_5526_1_1021 ec85815_5526_1_1335 (ec85815_5526_1_2870 P C i)

omit hf hc in
theorem ec85815_5526_1_2900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_633 P) ec85815_5526_1_1293 → @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1079 ec85815_5526_1_1293) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i (ec85815_5526_1_91 P) (ec85815_5526_1_633 P) ec85815_5526_1_1079 ec85815_5526_1_1293 (ec85815_5526_1_2875 P C i)

omit hf hc in
theorem ec85815_5526_1_2908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5526_1_134) (Nat.mul (nat_lit 1048576) ec85815_5526_1_966) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2036 P C i ec85815_5526_1_134 ec85815_5526_1_966 (nat_lit 1048576) (ec85815_5526_1_2893 P C i)

omit hf hc in
theorem ec85815_5526_1_2918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) ec85815_5526_1_125 ec85815_5526_1_1386 → @LE.le.{0} Real Real.instLE ec85815_5526_1_546 ec85815_5526_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1044 ec85815_5526_1_1386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2034 P C i ec85815_5526_1_546 ec85815_5526_1_125 ec85815_5526_1_1044 ec85815_5526_1_1386 (ec85815_5526_1_2894 P C i)

omit hf hc in
theorem ec85815_5526_1_2966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE ec85815_5526_1_546 ec85815_5526_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1044 ec85815_5526_1_1386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2918 P C i (ec85815_5526_1_2036 P C i ec85815_5526_1_66 ec85815_5526_1_1358 (nat_lit 256) (ec85815_5526_1_2028 P C i ec85815_5526_1_899 ec85815_5526_1_66 (ec85815_5526_1_2014 P C i) (ec85815_5526_1_2032 P C i)))

omit hf hc in
theorem ec85815_5526_1_2967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1044 ec85815_5526_1_1386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2966 P C i ec85815_5526_1_381

omit hf hc in
theorem ec85815_5526_1_2983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 26726399)) ec85815_5526_1_1572) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1572 Bool.false (nat_lit 26726399) (ec85815_5526_1_2967 P C i)

omit hf hc in
theorem ec85815_5526_1_2987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5526_1_71 ec85815_5526_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1021 ec85815_5526_1_1335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2897 P C i (ec85815_5526_1_2028 P C i ec85815_5526_1_860 ec85815_5526_1_71 (ec85815_5526_1_2008 P C i) (ec85815_5526_1_2118 P C i))

omit hf hc in
theorem ec85815_5526_1_2988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1021 ec85815_5526_1_1335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2987 P C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_5526_1_2997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 6841958399)) ec85815_5526_1_1555) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1555 Bool.false (nat_lit 6841958399) (ec85815_5526_1_2988 P C i)

omit hf hc in
theorem ec85815_5526_1_3006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1818 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1562 ec85815_5526_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1562 ec85815_5526_1_1818 Bool.false Bool.false (ec85815_5526_1_2997 P C i)

omit hf hc in
theorem ec85815_5526_1_3043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1079 ec85815_5526_1_1293) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2900 P C i (ec85815_5526_1_2299 P C i)

omit hf hc in
theorem ec85815_5526_1_3045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1079 ec85815_5526_1_1293) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3043 P C i (ec85815_5526_1_1252 P)

omit hf hc in
theorem ec85815_5526_1_3058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1274 ec85815_5526_1_1082) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2456 P C i (ec85815_5526_1_2859 P C i)

omit hf hc in
theorem ec85815_5526_1_3059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1274 ec85815_5526_1_1082) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3058 P C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5526_1_650 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 399) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_532 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec85815_5526_1_499 Bool.false (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 399)))))

omit hf hc in
theorem ec85815_5526_1_3063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_644 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1260 ec85815_5526_1_1081) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2497 P C i (ec85815_5526_1_2858 P C i)

omit hf hc in
theorem ec85815_5526_1_3065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1260 ec85815_5526_1_1081) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3063 P C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5526_1_644 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 9) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_536 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec85815_5526_1_488 Bool.false (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 9)))))

omit hf hc in
theorem ec85815_5526_1_3073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1680 ec85815_5526_1_1585) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2262 P C i (ec85815_5526_1_2983 P C i)

omit hf hc in
theorem ec85815_5526_1_3074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1535 ec85815_5526_1_1539) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1535 ec85815_5526_1_1539 Bool.false Bool.false (ec85815_5526_1_3065 P C i)

omit hf hc in
theorem ec85815_5526_1_3173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1032 ec85815_5526_1_1072) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2876 P C i (ec85815_5526_1_2831 P C i)

omit hf hc in
theorem ec85815_5526_1_3174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1032 ec85815_5526_1_1072) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3173 P C i (ec85815_5526_1_60 P)

omit hf hc in
theorem ec85815_5526_1_3182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 57)) ec85815_5526_1_1438) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1438 Bool.false (nat_lit 57) (ec85815_5526_1_3174 P C i)

omit hf hc in
theorem ec85815_5526_1_3193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1765 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1453 ec85815_5526_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1453 ec85815_5526_1_1765 Bool.false Bool.false (ec85815_5526_1_3182 P C i)

omit hf hc in
theorem ec85815_5526_1_3204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_511 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_1037 ec85815_5526_1_1015) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2877 P C i (ec85815_5526_1_2908 P C i)

omit hf hc in
theorem ec85815_5526_1_3228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1621 ec85815_5526_1_1549) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2739 P C i (ec85815_5526_1_3045 P C i)

omit hf hc in
theorem ec85815_5526_1_3232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1863 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1802 ec85815_5526_1_1863) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1802 ec85815_5526_1_1863 Bool.false Bool.false (ec85815_5526_1_3228 P C i)

omit hf hc in
theorem ec85815_5526_1_3291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1562 ec85815_5526_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3006 P C i (ec85815_5526_1_3073 P C i)

omit hf hc in
theorem ec85815_5526_1_3298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1875 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1874 ec85815_5526_1_1875) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1874 ec85815_5526_1_1875 Bool.false Bool.true (ec85815_5526_1_3291 P C i)

omit hf hc in
theorem ec85815_5526_1_3308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1535 ec85815_5526_1_1539) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3074 P C i (ec85815_5526_1_3059 P C i)

omit hf hc in
theorem ec85815_5526_1_3314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_561 P) (ec85815_5526_1_617 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1105 ec85815_5526_1_1421) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2862 P C i (ec85815_5526_1_3204 P C i)

omit hf hc in
theorem ec85815_5526_1_3315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1105 ec85815_5526_1_1421) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3314 P C i (ec85815_5526_1_693 P)

omit hf hc in
theorem ec85815_5526_1_3318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 57)) ec85815_5526_1_1611) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1611 Bool.true (nat_lit 57) (ec85815_5526_1_3315 P C i)

omit hf hc in
theorem ec85815_5526_1_3321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1570 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1615 ec85815_5526_1_1570) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1615 ec85815_5526_1_1570 Bool.true Bool.false (ec85815_5526_1_3318 P C i)

omit hf hc in
theorem ec85815_5526_1_3345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1802 ec85815_5526_1_1863) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3232 P C i (ec85815_5526_1_3009 P C i)

omit hf hc in
theorem ec85815_5526_1_3380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1568 ec85815_5526_1_1781) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3003 P C i (ec85815_5526_1_3308 P C i)

omit hf hc in
theorem ec85815_5526_1_3381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1944 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1854 ec85815_5526_1_1944) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1854 ec85815_5526_1_1944 Bool.false Bool.false (ec85815_5526_1_3380 P C i)

omit hf hc in
theorem ec85815_5526_1_3384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1615 ec85815_5526_1_1570) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3321 P C i (ec85815_5526_1_3001 P C i)

omit hf hc in
theorem ec85815_5526_1_3405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1640 ec85815_5526_1_1807) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2653 P C i (ec85815_5526_1_3384 P C i)

omit hf hc in
theorem ec85815_5526_1_3406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1453 ec85815_5526_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3193 P C i (ec85815_5526_1_3336 P C i)

omit hf hc in
theorem ec85815_5526_1_3428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1854 ec85815_5526_1_1944) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3381 P C i (ec85815_5526_1_3345 P C i)

omit hf hc in
theorem ec85815_5526_1_3430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1874 ec85815_5526_1_1875) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3298 P C i (ec85815_5526_1_3405 P C i)

omit hf hc in
theorem ec85815_5526_1_3433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_2066 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_2006 ec85815_5526_1_2066) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_2006 ec85815_5526_1_2066 Bool.true Bool.true (ec85815_5526_1_3430 P C i)

omit hf hc in
theorem ec85815_5526_1_3469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) (Nat.add ec85815_5526_1_2097 ec85815_5526_1_2102) (ec85815_5526_1_3463 P C i ec85815_5526_1_2097 ec85815_5526_1_2102 Bool.true Bool.true (ec85815_5526_1_3463 P C i ec85815_5526_1_1915 ec85815_5526_1_2025 Bool.true Bool.false (ec85815_5526_1_3463 P C i ec85815_5526_1_1799 ec85815_5526_1_1833 Bool.true Bool.false (ec85815_5526_1_3463 P C i ec85815_5526_1_1552 ec85815_5526_1_1607 Bool.false Bool.true (ec85815_5526_1_3017 P C i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5526_1_3460 P i) (ec85815_5526_1_766 P) (@And.right (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 400) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 399) (instOfNatNat (nat_lit 399))) (@Nat.instNeZeroSucc ec85815_5526_1_110))))) (ec85815_5526_1_3461 P i)) (@LE.le.{0} Real Real.instLE (ec85815_5526_1_3461 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec85815_5526_1_499)) (@And.right (@LT.lt.{0} Nat instLTNat ec85815_5526_1_112 (ec85815_5526_1_57 P i)) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 400) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 399) (instOfNatNat (nat_lit 399))) (@Nat.instNeZeroSucc ec85815_5526_1_110))))) (ec85815_5526_1_3461 P i)) (@LE.le.{0} Real Real.instLE (ec85815_5526_1_3461 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec85815_5526_1_499))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.prime_bounds P i hi))) (ec85815_5526_1_3468 P C i h))) (ec85815_5526_1_3335 P C i)) (ec85815_5526_1_3406 P C i)) (ec85815_5526_1_3428 P C i)) (ec85815_5526_1_3433 P C i (ec85815_5526_1_3423 P C i (ec85815_5526_1_3463 P C i ec85815_5526_1_1821 ec85815_5526_1_1830 Bool.true Bool.false (ec85815_5526_1_3463 P C i ec85815_5526_1_1558 ec85815_5526_1_1704 Bool.true Bool.false (ec85815_5526_1_3015 P C i (ec85815_5526_1_943 P C (ec85815_5526_1_3464 P C i) (ec85815_5526_1_3466 P C i h) (ec85815_5526_1_1712 P C))) (ec85815_5526_1_3223 P C i)) (ec85815_5526_1_3463 P C i ec85815_5526_1_1730 ec85815_5526_1_1533 Bool.false Bool.false (ec85815_5526_1_3120 P C i ((ec85815_5526_1_3465 P C i).2.2.2.2.1 (ec85815_5526_1_3467 P C i h))) (ec85815_5526_1_3060 P C i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5526_1_3462 P C) (ec85815_5526_1_821 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.precision_hi P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_5526_1_3462 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_5526_1_3462 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_5526_1_3464 P C i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_5526_1_3462 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_3460 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_5526_1_3464 P C i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_5526_1_3465 P C i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_3460 P i) (ec85815_5526_1_3468 P C i h))) (ec85815_5526_1_3467 P C i h)))))))))) (@Eq.refl.{1} Bool Bool.true)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec47247_6126_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_155 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_155 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_155 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_155 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_155 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_155 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_155 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_155 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_155 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_259 P (ec47247_6126_1_155 P)).2.2.2.2

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1227 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1235 :
    Nat :=
  ec47247_6126_1_1229 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1248 :
    Nat :=
  ec47247_6126_1_1227 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1291 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_6126_1_1235

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1292 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6126_1_1235

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1295 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_1235

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1296 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1248

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1300 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_83

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1310 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_83

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1337 :
    Nat :=
  Nat.mul (nat_lit 1) ec47247_6126_1_1310

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1341 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_1300

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1343 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_129

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1346 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_129

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1355 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 291351122527125631104098140159)) ec47247_6126_1_1295

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1385 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_219

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1389 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1343

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1403 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_314

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1416 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_314

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1439 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_430

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1451 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_430

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1466 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_566

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1480 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_566

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1484 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1451

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1526 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_6126_1_1466

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1529 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_621

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1533 :
    Nat :=
  Nat.mul (nat_lit 360) ec47247_6126_1_1480

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1547 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_621

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1578 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_653

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1580 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_653

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1608 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_716

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1614 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_716

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1626 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_755

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1639 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_755

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1647 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_781

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1650 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_781

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1657 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_6126_1_1639

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1677 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_847

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1679 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_847

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1690 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_873

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1698 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_873

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1705 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_921

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1707 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_921

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1716 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_976

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1721 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_976

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1729 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_1016

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1732 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_1016

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1748 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_1732

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1754 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_1062

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1763 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_1062

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1769 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1763

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1773 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_1104

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1774 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_1104

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1787 :
    Nat :=
  ec47247_6126_1_1229 ec47247_6126_1_1145

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1794 :
    Nat :=
  ec47247_6126_1_1227 ec47247_6126_1_1145

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1867 :
    Nat :=
  Nat.add ec47247_6126_1_1341 ec47247_6126_1_1292

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1901 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec47247_6126_1_1867

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1906 :
    Nat :=
  Nat.add ec47247_6126_1_1296 ec47247_6126_1_1403

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1922 :
    Nat :=
  ec47247_6126_1_55 ec47247_6126_1_1906

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1942 :
    Nat :=
  Nat.add ec47247_6126_1_1385 ec47247_6126_1_1439

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1967 :
    Nat :=
  Nat.add ec47247_6126_1_1416 ec47247_6126_1_1480

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1992 :
    Nat :=
  ec47247_6126_1_55 ec47247_6126_1_1967

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1998 :
    Nat :=
  Nat.add ec47247_6126_1_1626 ec47247_6126_1_1337

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2011 :
    Nat :=
  Nat.add ec47247_6126_1_1484 ec47247_6126_1_1578

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2029 :
    Nat :=
  ec47247_6126_1_44 ec47247_6126_1_2011

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2044 :
    Nat :=
  ec47247_6126_1_1748 ec47247_6126_1_1291

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2049 :
    Nat :=
  Nat.add ec47247_6126_1_1580 ec47247_6126_1_1614

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2061 :
    Nat :=
  ec47247_6126_1_80 ec47247_6126_1_2049

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2063 :
    Nat :=
  Nat.add ec47247_6126_1_1389 ec47247_6126_1_1732

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2071 :
    Nat :=
  Nat.add ec47247_6126_1_1526 ec47247_6126_1_1677

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2080 :
    Nat :=
  Nat.add ec47247_6126_1_1690 ec47247_6126_1_1547

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2084 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2071

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2085 :
    Nat :=
  ec47247_6126_1_44 ec47247_6126_1_2063

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2090 :
    Nat :=
  Nat.add ec47247_6126_1_1346 ec47247_6126_1_1787

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2095 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2080

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2106 :
    Nat :=
  Nat.add ec47247_6126_1_1679 ec47247_6126_1_1647

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2112 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2106

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2116 :
    Nat :=
  Nat.add ec47247_6126_1_1533 ec47247_6126_1_1773

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2118 :
    Nat :=
  Nat.add ec47247_6126_1_1769 ec47247_6126_1_1578

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2120 :
    Nat :=
  Nat.add ec47247_6126_1_1650 ec47247_6126_1_1716

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2122 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2116

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2125 :
    Nat :=
  ec47247_6126_1_18 ec47247_6126_1_2118

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2126 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2120

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2130 :
    Nat :=
  Nat.add ec47247_6126_1_1707 ec47247_6126_1_1721

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2150 :
    Nat :=
  Nat.add ec47247_6126_1_1774 ec47247_6126_1_1705

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2155 :
    Nat :=
  ec47247_6126_1_1748 ec47247_6126_1_1754

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2157 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2150

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2183 :
    Nat :=
  Nat.add ec47247_6126_1_1529 ec47247_6126_1_1998

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2192 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2183

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2226 :
    Nat :=
  Nat.add ec47247_6126_1_1794 ec47247_6126_1_1942

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2231 :
    Nat :=
  Nat.add ec47247_6126_1_1657 ec47247_6126_1_2044

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2233 :
    Nat :=
  ec47247_6126_1_16 ec47247_6126_1_2226

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2236 :
    Nat :=
  ec47247_6126_1_78 ec47247_6126_1_2231

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2239 :
    Nat :=
  Nat.add ec47247_6126_1_2125 ec47247_6126_1_1355

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2262 :
    Nat :=
  Nat.add ec47247_6126_1_1729 ec47247_6126_1_2090

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2263 :
    Nat :=
  ec47247_6126_1_16 ec47247_6126_1_2262

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2277 :
    Nat :=
  Nat.add ec47247_6126_1_1608 ec47247_6126_1_2155

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2280 :
    Nat :=
  Nat.add ec47247_6126_1_2130 ec47247_6126_1_1698

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2284 :
    Nat :=
  ec47247_6126_1_80 ec47247_6126_1_2277

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2285 :
    Nat :=
  ec47247_6126_1_32 ec47247_6126_1_2280

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2306 :
    Nat :=
  Nat.add ec47247_6126_1_1992 ec47247_6126_1_2061

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2320 :
    Nat :=
  Nat.add ec47247_6126_1_2029 ec47247_6126_1_2085

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2358 :
    Nat :=
  Nat.add ec47247_6126_1_2236 ec47247_6126_1_1922

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2403 :
    Nat :=
  Nat.add ec47247_6126_1_2122 ec47247_6126_1_2233

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2426 :
    Nat :=
  Nat.add ec47247_6126_1_1901 ec47247_6126_1_2306

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2434 :
    Nat :=
  Nat.add ec47247_6126_1_2095 ec47247_6126_1_2285

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2435 :
    Nat :=
  Nat.add ec47247_6126_1_2112 ec47247_6126_1_2284

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2437 :
    Nat :=
  Nat.add ec47247_6126_1_2157 ec47247_6126_1_2263

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2466 :
    Nat :=
  Nat.add ec47247_6126_1_2192 ec47247_6126_1_2320

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2511 :
    Nat :=
  Nat.add ec47247_6126_1_2084 ec47247_6126_1_2437

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2512 :
    Nat :=
  Nat.add ec47247_6126_1_2126 ec47247_6126_1_2434

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2529 :
    Nat :=
  Nat.add ec47247_6126_1_2239 ec47247_6126_1_2426

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2604 :
    Nat :=
  Nat.add ec47247_6126_1_2358 ec47247_6126_1_2466

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2655 :
    Nat :=
  Nat.add ec47247_6126_1_2403 ec47247_6126_1_2512

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2658 :
    Nat :=
  Nat.add ec47247_6126_1_2435 ec47247_6126_1_2511

omit hL in
theorem ec47247_6126_1_2716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)

omit hL in
theorem ec47247_6126_1_2717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)

omit hL in
theorem ec47247_6126_1_2718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)

omit hL in
theorem ec47247_6126_1_2719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)

omit hL in
theorem ec47247_6126_1_2720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2715 P)

omit hL in
theorem ec47247_6126_1_2728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2715 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2747 :
    Nat :=
  Nat.add ec47247_6126_1_2529 ec47247_6126_1_2658

omit hL in
theorem ec47247_6126_1_2749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) ec47247_6126_1_177 ec47247_6126_1_1235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_177) (Nat.mul n ec47247_6126_1_1235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2725 P ec47247_6126_1_177 ec47247_6126_1_1235

omit hL in
theorem ec47247_6126_1_2752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1768 P) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2727 P (ec47247_6126_1_1768 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2756 :
    Nat :=
  Nat.add ec47247_6126_1_2655 ec47247_6126_1_2604

omit hL in
theorem ec47247_6126_1_2802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_1145 (ec47247_6126_1_2709 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_1145 (ec47247_6126_1_1668 P) (ec47247_6126_1_2709 P) (ec47247_6126_1_2719 P)

omit hL in
theorem ec47247_6126_1_2838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_1104 (ec47247_6126_1_2706 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_1104 (ec47247_6126_1_964 P) (ec47247_6126_1_2706 P) (ec47247_6126_1_2802 P)

omit hL in
theorem ec47247_6126_1_2860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_1062 (ec47247_6126_1_2691 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_1062 (ec47247_6126_1_1197 P) (ec47247_6126_1_2691 P) (ec47247_6126_1_2838 P)

omit hL in
theorem ec47247_6126_1_2890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_1197 P))) (Nat.mul (nat_lit 4) ec47247_6126_1_1763) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2722 P (ec47247_6126_1_1197 P) ec47247_6126_1_1763 (nat_lit 4) (ec47247_6126_1_2717 P ec47247_6126_1_1062 (ec47247_6126_1_1197 P) (ec47247_6126_1_2691 P) (ec47247_6126_1_2838 P))

omit hL in
theorem ec47247_6126_1_2934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_1016 (ec47247_6126_1_2667 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_1016 (ec47247_6126_1_1768 P) (ec47247_6126_1_2667 P) (ec47247_6126_1_2860 P)

omit hL in
theorem ec47247_6126_1_2935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1768 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_1016) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_1016 (ec47247_6126_1_1768 P) (ec47247_6126_1_2667 P) (ec47247_6126_1_2860 P)

omit hL in
theorem ec47247_6126_1_2936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_1768 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_1016) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_1016 (ec47247_6126_1_1768 P) (ec47247_6126_1_2667 P) (ec47247_6126_1_2860 P)

omit hL in
theorem ec47247_6126_1_2967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1578 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1769 ec47247_6126_1_1578) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1769 ec47247_6126_1_1578 (ec47247_6126_1_2890 P)

omit hL in
theorem ec47247_6126_1_3012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) ec47247_6126_1_268 ec47247_6126_1_1291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1732 ec47247_6126_1_1291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2752 P ec47247_6126_1_268 ec47247_6126_1_1732 ec47247_6126_1_1291 (ec47247_6126_1_2936 P)

omit hL in
theorem ec47247_6126_1_3025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1197 P) ec47247_6126_1_1754 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P)) (Nat.add ec47247_6126_1_1732 ec47247_6126_1_1754) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2752 P (ec47247_6126_1_1197 P) ec47247_6126_1_1732 ec47247_6126_1_1754 (ec47247_6126_1_2936 P)

omit hL in
theorem ec47247_6126_1_3027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1714 P) ec47247_6126_1_2090 → @Eq.{1} Real (ec47247_6126_1_1768 P) (ec47247_6126_1_1714 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1729 ec47247_6126_1_2090) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2728 P (ec47247_6126_1_1768 P) (ec47247_6126_1_1714 P) ec47247_6126_1_1729 ec47247_6126_1_2090 (ec47247_6126_1_2935 P)

omit hL in
theorem ec47247_6126_1_3046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_98 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_976) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_976 (ec47247_6126_1_98 P) (ec47247_6126_1_2665 P) (ec47247_6126_1_2934 P)

omit hL in
theorem ec47247_6126_1_3047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_98 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_976) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_976 (ec47247_6126_1_98 P) (ec47247_6126_1_2665 P) (ec47247_6126_1_2934 P)

omit hL in
theorem ec47247_6126_1_3048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_976 (ec47247_6126_1_2665 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_976 (ec47247_6126_1_98 P) (ec47247_6126_1_2665 P) (ec47247_6126_1_2934 P)

omit hL in
theorem ec47247_6126_1_3182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1038 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_921) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_921 (ec47247_6126_1_1038 P) (ec47247_6126_1_2656 P) (ec47247_6126_1_3048 P)

omit hL in
theorem ec47247_6126_1_3183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_921 (ec47247_6126_1_2656 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_921 (ec47247_6126_1_1038 P) (ec47247_6126_1_2656 P) (ec47247_6126_1_3048 P)

omit hL in
theorem ec47247_6126_1_3185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_1038 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_921) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_921 (ec47247_6126_1_1038 P) (ec47247_6126_1_2656 P) (ec47247_6126_1_3048 P)

omit hL in
theorem ec47247_6126_1_3231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_98 P)) ec47247_6126_1_1721 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1038 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1707 ec47247_6126_1_1721) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2715 P) (ec47247_6126_1_1038 P) (ec47247_6126_1_98 P) ec47247_6126_1_1707 ec47247_6126_1_1721 (ec47247_6126_1_3182 P)

omit hL in
theorem ec47247_6126_1_3264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1237 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_873) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_873 (ec47247_6126_1_1237 P) (ec47247_6126_1_2649 P) (ec47247_6126_1_3183 P)

omit hL in
theorem ec47247_6126_1_3265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_873 (ec47247_6126_1_2649 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_873 (ec47247_6126_1_1237 P) (ec47247_6126_1_2649 P) (ec47247_6126_1_3183 P)

omit hL in
theorem ec47247_6126_1_3266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_1237 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_873) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_873 (ec47247_6126_1_1237 P) (ec47247_6126_1_2649 P) (ec47247_6126_1_3183 P)

omit hL in
theorem ec47247_6126_1_3316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_2087 P) ec47247_6126_1_1547 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1237 P) (ec47247_6126_1_2087 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1690 ec47247_6126_1_1547) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P (ec47247_6126_1_1237 P) (ec47247_6126_1_2087 P) ec47247_6126_1_1690 ec47247_6126_1_1547 (ec47247_6126_1_3264 P)

omit hL in
theorem ec47247_6126_1_3327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_893 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_847) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_847 (ec47247_6126_1_893 P) (ec47247_6126_1_2589 P) (ec47247_6126_1_3265 P)

omit hL in
theorem ec47247_6126_1_3328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_847 (ec47247_6126_1_2589 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_847 (ec47247_6126_1_893 P) (ec47247_6126_1_2589 P) (ec47247_6126_1_3265 P)

omit hL in
theorem ec47247_6126_1_3329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_893 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_847) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_847 (ec47247_6126_1_893 P) (ec47247_6126_1_2589 P) (ec47247_6126_1_3265 P)

omit hL in
theorem ec47247_6126_1_3375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_956 P) ec47247_6126_1_1647 → @Eq.{1} Real (ec47247_6126_1_956 P) (ec47247_6126_1_893 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1679 ec47247_6126_1_1647) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2724 P (ec47247_6126_1_893 P) (ec47247_6126_1_956 P) ec47247_6126_1_1679 ec47247_6126_1_1647 (ec47247_6126_1_3327 P)

omit hL in
theorem ec47247_6126_1_3385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P)) (Nat.add ec47247_6126_1_1732 ec47247_6126_1_1754) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3025 P (ec47247_6126_1_2718 P ec47247_6126_1_1062 (ec47247_6126_1_1197 P) (ec47247_6126_1_2691 P) (ec47247_6126_1_2838 P))

omit hL in
theorem ec47247_6126_1_3393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_956 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_781) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_781 (ec47247_6126_1_956 P) (ec47247_6126_1_2564 P) (ec47247_6126_1_3328 P)

omit hL in
theorem ec47247_6126_1_3394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_781 (ec47247_6126_1_2564 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_781 (ec47247_6126_1_956 P) (ec47247_6126_1_2564 P) (ec47247_6126_1_3328 P)

omit hL in
theorem ec47247_6126_1_3395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_956 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_781) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_781 (ec47247_6126_1_956 P) (ec47247_6126_1_2564 P) (ec47247_6126_1_3328 P)

omit hL in
theorem ec47247_6126_1_3426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_98 P) ec47247_6126_1_1716 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1650 ec47247_6126_1_1716) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2720 P (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) ec47247_6126_1_1650 ec47247_6126_1_1716 (ec47247_6126_1_3395 P)

omit hL in
theorem ec47247_6126_1_3431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1038 P) (ec47247_6126_1_964 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1774 ec47247_6126_1_1705) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2724 P (ec47247_6126_1_964 P) (ec47247_6126_1_1038 P) ec47247_6126_1_1774 ec47247_6126_1_1705 (ec47247_6126_1_2717 P ec47247_6126_1_1104 (ec47247_6126_1_964 P) (ec47247_6126_1_2706 P) (ec47247_6126_1_2802 P)) (ec47247_6126_1_3185 P)

omit hL in
theorem ec47247_6126_1_3432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1774 ec47247_6126_1_1705) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3431 P (ec47247_6126_1_996 P)

omit hL in
theorem ec47247_6126_1_3437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_755 (ec47247_6126_1_2536 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_755 (ec47247_6126_1_1783 P) (ec47247_6126_1_2536 P) (ec47247_6126_1_3394 P)

omit hL in
theorem ec47247_6126_1_3438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1783 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_755) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_755 (ec47247_6126_1_1783 P) (ec47247_6126_1_2536 P) (ec47247_6126_1_3394 P)

omit hL in
theorem ec47247_6126_1_3439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_1783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_755) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_755 (ec47247_6126_1_1783 P) (ec47247_6126_1_2536 P) (ec47247_6126_1_3394 P)

omit hL in
theorem ec47247_6126_1_3468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_6126_1_2150) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2150 Bool.false (nat_lit 1638399) (ec47247_6126_1_3432 P)

omit hL in
theorem ec47247_6126_1_3475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_1783 P))) (Nat.mul (nat_lit 65536) ec47247_6126_1_1639) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2722 P (ec47247_6126_1_1783 P) ec47247_6126_1_1639 (nat_lit 65536) (ec47247_6126_1_3438 P)

omit hL in
theorem ec47247_6126_1_3477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) ec47247_6126_1_792 ec47247_6126_1_1337 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1783 P) ec47247_6126_1_792) (Nat.add ec47247_6126_1_1626 ec47247_6126_1_1337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2727 P (ec47247_6126_1_1783 P) ec47247_6126_1_792 ec47247_6126_1_1626 ec47247_6126_1_1337 (ec47247_6126_1_3439 P)

omit hL in
theorem ec47247_6126_1_3487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_716) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_716 (ec47247_6126_1_2073 P) (ec47247_6126_1_2454 P) (ec47247_6126_1_3437 P)

omit hL in
theorem ec47247_6126_1_3488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_2073 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_716) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_716 (ec47247_6126_1_2073 P) (ec47247_6126_1_2454 P) (ec47247_6126_1_3437 P)

omit hL in
theorem ec47247_6126_1_3489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_716 (ec47247_6126_1_2454 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_716 (ec47247_6126_1_2073 P) (ec47247_6126_1_2454 P) (ec47247_6126_1_3437 P)

omit hL in
theorem ec47247_6126_1_3509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2157 ec47247_6126_1_2263) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2157 ec47247_6126_1_2263 Bool.false Bool.false (ec47247_6126_1_3468 P)

omit hL in
theorem ec47247_6126_1_3511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1775 P ec47247_6126_1_268) ec47247_6126_1_2044 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_1783 P)) (ec47247_6126_1_1775 P ec47247_6126_1_268) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1657 ec47247_6126_1_2044) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_1783 P)) (ec47247_6126_1_1775 P ec47247_6126_1_268) ec47247_6126_1_1657 ec47247_6126_1_2044 (ec47247_6126_1_3475 P)

omit hL in
theorem ec47247_6126_1_3525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_653) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_653 (ec47247_6126_1_1193 P) (ec47247_6126_1_2428 P) (ec47247_6126_1_3489 P)

omit hL in
theorem ec47247_6126_1_3526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_653 (ec47247_6126_1_2428 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_653 (ec47247_6126_1_1193 P) (ec47247_6126_1_2428 P) (ec47247_6126_1_3489 P)

omit hL in
theorem ec47247_6126_1_3527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_653) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_653 (ec47247_6126_1_1193 P) (ec47247_6126_1_2428 P) (ec47247_6126_1_3489 P)

omit hL in
theorem ec47247_6126_1_3529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_2038 P) ec47247_6126_1_2155 → @Eq.{1} Real (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1608 ec47247_6126_1_2155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2728 P (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) ec47247_6126_1_1608 ec47247_6126_1_2155 (ec47247_6126_1_3488 P)

omit hL in
theorem ec47247_6126_1_3550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_2073 P) ec47247_6126_1_1614 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1580 ec47247_6126_1_1614) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) ec47247_6126_1_1580 ec47247_6126_1_1614 (ec47247_6126_1_3525 P)

omit hL in
theorem ec47247_6126_1_3551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_2087 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_621) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_621 (ec47247_6126_1_2087 P) (ec47247_6126_1_2240 P) (ec47247_6126_1_3526 P)

omit hL in
theorem ec47247_6126_1_3552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_2087 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_621) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_621 (ec47247_6126_1_2087 P) (ec47247_6126_1_2240 P) (ec47247_6126_1_3526 P)

omit hL in
theorem ec47247_6126_1_3553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_621 (ec47247_6126_1_2240 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_621 (ec47247_6126_1_2087 P) (ec47247_6126_1_2240 P) (ec47247_6126_1_3526 P)

omit hL in
theorem ec47247_6126_1_3574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_566) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_566 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2199 P) (ec47247_6126_1_3553 P)

omit hL in
theorem ec47247_6126_1_3575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_566) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_566 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2199 P) (ec47247_6126_1_3553 P)

omit hL in
theorem ec47247_6126_1_3576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_566 (ec47247_6126_1_2199 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_566 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2199 P) (ec47247_6126_1_3553 P)

omit hL in
theorem ec47247_6126_1_3577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1038 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1707 ec47247_6126_1_1721) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3231 P (ec47247_6126_1_3046 P)

omit hL in
theorem ec47247_6126_1_3579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1951 P) ec47247_6126_1_1998 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2087 P) (ec47247_6126_1_1951 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1529 ec47247_6126_1_1998) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2720 P (ec47247_6126_1_2087 P) (ec47247_6126_1_1951 P) ec47247_6126_1_1529 ec47247_6126_1_1998 (ec47247_6126_1_3551 P)

omit hL in
theorem ec47247_6126_1_3597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 360) ec47247_6126_1_1480) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2725 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1480 (nat_lit 360) (ec47247_6126_1_3574 P)

omit hL in
theorem ec47247_6126_1_3598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec47247_6126_1_1466) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2722 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1466 (nat_lit 10000) (ec47247_6126_1_3575 P)

omit hL in
theorem ec47247_6126_1_3600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_430 (ec47247_6126_1_1971 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_430 (ec47247_6126_1_1455 P) (ec47247_6126_1_1971 P) (ec47247_6126_1_3576 P)

omit hL in
theorem ec47247_6126_1_3601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_1455 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_430) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_430 (ec47247_6126_1_1455 P) (ec47247_6126_1_1971 P) (ec47247_6126_1_3576 P)

omit hL in
theorem ec47247_6126_1_3602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1455 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_430) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_430 (ec47247_6126_1_1455 P) (ec47247_6126_1_1971 P) (ec47247_6126_1_3576 P)

omit hL in
theorem ec47247_6126_1_3605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1237 P) ec47247_6126_1_1698 → @Eq.{1} Real (ec47247_6126_1_1237 P) (ec47247_6126_1_1135 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2130 ec47247_6126_1_1698) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2724 P (ec47247_6126_1_1135 P) (ec47247_6126_1_1237 P) ec47247_6126_1_2130 ec47247_6126_1_1698 (ec47247_6126_1_3577 P)

omit hL in
theorem ec47247_6126_1_3627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_95 P))) ec47247_6126_1_1533 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2715 P) (ec47247_6126_1_95 P) ec47247_6126_1_1533 (ec47247_6126_1_3597 P)

omit hL in
theorem ec47247_6126_1_3630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_893 P) ec47247_6126_1_1677 → @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1526 ec47247_6126_1_1677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2724 P (ec47247_6126_1_94 P) (ec47247_6126_1_893 P) ec47247_6126_1_1526 ec47247_6126_1_1677 (ec47247_6126_1_3598 P)

omit hL in
theorem ec47247_6126_1_3631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_314) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_314 (ec47247_6126_1_732 P) (ec47247_6126_1_1746 P) (ec47247_6126_1_3600 P)

omit hL in
theorem ec47247_6126_1_3632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_314 (ec47247_6126_1_1746 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_314 (ec47247_6126_1_732 P) (ec47247_6126_1_1746 P) (ec47247_6126_1_3600 P)

omit hL in
theorem ec47247_6126_1_3633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_732 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_314) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_314 (ec47247_6126_1_732 P) (ec47247_6126_1_1746 P) (ec47247_6126_1_3600 P)

omit hL in
theorem ec47247_6126_1_3634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_1455 P))) (Nat.mul (nat_lit 4) ec47247_6126_1_1451) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2722 P (ec47247_6126_1_1455 P) ec47247_6126_1_1451 (nat_lit 4) (ec47247_6126_1_3602 P)

omit hL in
theorem ec47247_6126_1_3655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_964 P) ec47247_6126_1_1773 → @Eq.{1} Real (ec47247_6126_1_964 P) (ec47247_6126_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1533 ec47247_6126_1_1773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2724 P (ec47247_6126_1_118 P) (ec47247_6126_1_964 P) ec47247_6126_1_1533 ec47247_6126_1_1773 (ec47247_6126_1_3627 P)

omit hL in
theorem ec47247_6126_1_3657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_219 (ec47247_6126_1_691 P) (ec47247_6126_1_1387 P) (ec47247_6126_1_3632 P)

omit hL in
theorem ec47247_6126_1_3658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_219 (ec47247_6126_1_691 P) (ec47247_6126_1_1387 P) (ec47247_6126_1_3632 P)

omit hL in
theorem ec47247_6126_1_3659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_219 (ec47247_6126_1_1387 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_219 (ec47247_6126_1_691 P) (ec47247_6126_1_1387 P) (ec47247_6126_1_3632 P)

omit hL in
theorem ec47247_6126_1_3660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1480 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1416 ec47247_6126_1_1480) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2720 P (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1416 ec47247_6126_1_1480 (ec47247_6126_1_3633 P)

omit hL in
theorem ec47247_6126_1_3661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1578 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1484 ec47247_6126_1_1578) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1484 ec47247_6126_1_1578 (ec47247_6126_1_3634 P)

omit hL in
theorem ec47247_6126_1_3673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_155 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_129 (ec47247_6126_1_155 P) ec47247_6126_1_1105 (ec47247_6126_1_3659 P)

omit hL in
theorem ec47247_6126_1_3674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_129 ec47247_6126_1_1105 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_129 (ec47247_6126_1_155 P) ec47247_6126_1_1105 (ec47247_6126_1_3659 P)

omit hL in
theorem ec47247_6126_1_3675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (ec47247_6126_1_155 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_129 (ec47247_6126_1_155 P) ec47247_6126_1_1105 (ec47247_6126_1_3659 P)

omit hL in
theorem ec47247_6126_1_3676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1455 P) ec47247_6126_1_1439 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_691 P) (ec47247_6126_1_1455 P)) (Nat.add ec47247_6126_1_1385 ec47247_6126_1_1439) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2727 P (ec47247_6126_1_691 P) (ec47247_6126_1_1455 P) ec47247_6126_1_1385 ec47247_6126_1_1439 (ec47247_6126_1_3658 P)

omit hL in
theorem ec47247_6126_1_3680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1650 ec47247_6126_1_1716) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3426 P (ec47247_6126_1_3047 P)

omit hL in
theorem ec47247_6126_1_3682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1650 ec47247_6126_1_1716) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3680 P (ec47247_6126_1_1662 P)

omit hL in
theorem ec47247_6126_1_3693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 ec47247_6126_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P ec47247_6126_1_83 ec47247_6126_1_739 ec47247_6126_1_466 (ec47247_6126_1_3674 P)

omit hL in
theorem ec47247_6126_1_3694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) ec47247_6126_1_83 ec47247_6126_1_466 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2716 P ec47247_6126_1_83 ec47247_6126_1_739 ec47247_6126_1_466 (ec47247_6126_1_3674 P)

omit hL in
theorem ec47247_6126_1_3695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) ec47247_6126_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 ec47247_6126_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P ec47247_6126_1_83 ec47247_6126_1_739 ec47247_6126_1_466 (ec47247_6126_1_3674 P)

omit hL in
theorem ec47247_6126_1_3696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_155 P))) (Nat.mul (nat_lit 4) ec47247_6126_1_1343) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2722 P (ec47247_6126_1_155 P) ec47247_6126_1_1343 (nat_lit 4) (ec47247_6126_1_3673 P)

omit hL in
theorem ec47247_6126_1_3699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1668 P) ec47247_6126_1_1787 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P)) (Nat.add ec47247_6126_1_1346 ec47247_6126_1_1787) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2727 P (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P) ec47247_6126_1_1346 ec47247_6126_1_1787 (ec47247_6126_1_3675 P)

omit hL in
theorem ec47247_6126_1_3703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_6126_1_2120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2120 Bool.false (nat_lit 1638399) (ec47247_6126_1_3682 P)

omit hL in
theorem ec47247_6126_1_3710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1192 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2718 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1165404490108502524545525351840)) (ec47247_6126_1_3694 P)

omit hL in
theorem ec47247_6126_1_3711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1192 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2717 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1165404490108502524545525351840)) (ec47247_6126_1_3694 P)

omit hL in
theorem ec47247_6126_1_3712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6126_1_739)) (Nat.mul (nat_lit 100) ec47247_6126_1_1300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2722 P ec47247_6126_1_739 ec47247_6126_1_1300 (nat_lit 100) (ec47247_6126_1_3693 P)

omit hL in
theorem ec47247_6126_1_3713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec47247_6126_1_739) (Nat.mul (nat_lit 1) ec47247_6126_1_1310) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2725 P ec47247_6126_1_739 ec47247_6126_1_1310 (nat_lit 1) (ec47247_6126_1_3695 P)

omit hL in
theorem ec47247_6126_1_3715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_1768 P) ec47247_6126_1_1732 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1389 ec47247_6126_1_1732) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) ec47247_6126_1_1389 ec47247_6126_1_1732 (ec47247_6126_1_3696 P)

omit hL in
theorem ec47247_6126_1_3717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1769 ec47247_6126_1_1578) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2967 P (ec47247_6126_1_3527 P)

omit hL in
theorem ec47247_6126_1_3720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2434 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2126 ec47247_6126_1_2434) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2126 ec47247_6126_1_2434 Bool.false Bool.true (ec47247_6126_1_3703 P)

omit hL in
theorem ec47247_6126_1_3722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_6126_1_177) (Nat.mul (nat_lit 70) ec47247_6126_1_1235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2749 P (nat_lit 70) (ec47247_6126_1_3710 P)

omit hL in
theorem ec47247_6126_1_3723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177)) (Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1248) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2722 P ec47247_6126_1_177 ec47247_6126_1_1248 (nat_lit 18446744073709551616) (ec47247_6126_1_3711 P)

omit hL in
theorem ec47247_6126_1_3724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_6126_1_177) (Nat.mul (nat_lit 1048576) ec47247_6126_1_1235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2749 P (nat_lit 1048576) (ec47247_6126_1_3710 P)

omit hL in
theorem ec47247_6126_1_3725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) ec47247_6126_1_267 ec47247_6126_1_1292 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1341 ec47247_6126_1_1292) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P ec47247_6126_1_778 ec47247_6126_1_267 ec47247_6126_1_1341 ec47247_6126_1_1292 (ec47247_6126_1_3712 P)

omit hL in
theorem ec47247_6126_1_3730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_964 P) (ec47247_6126_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1533 ec47247_6126_1_1773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3655 P (ec47247_6126_1_2718 P ec47247_6126_1_1104 (ec47247_6126_1_964 P) (ec47247_6126_1_2706 P) (ec47247_6126_1_2802 P))

omit hL in
theorem ec47247_6126_1_3731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1533 ec47247_6126_1_1773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3730 P (ec47247_6126_1_1835 P)

omit hL in
theorem ec47247_6126_1_3735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add (nat_lit 0) ec47247_6126_1_1235) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_1235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2715 P)) (ec47247_6126_1_3710 P)

omit hL in
theorem ec47247_6126_1_3736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add (nat_lit 0) ec47247_6126_1_1235) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3735 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_6126_1_3737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P)) (Nat.add ec47247_6126_1_1346 ec47247_6126_1_1787) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3699 P (ec47247_6126_1_2718 P ec47247_6126_1_1145 (ec47247_6126_1_1668 P) (ec47247_6126_1_2709 P) (ec47247_6126_1_2719 P))

omit hL in
theorem ec47247_6126_1_3739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (ec47247_6126_1_732 P) ec47247_6126_1_1403 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1296 ec47247_6126_1_1403) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2726 P ec47247_6126_1_271 (ec47247_6126_1_732 P) ec47247_6126_1_1296 ec47247_6126_1_1403 (ec47247_6126_1_3723 P)

omit hL in
theorem ec47247_6126_1_3747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_6126_1_2116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2116 Bool.false (nat_lit 1638399) (ec47247_6126_1_3731 P)

omit hL in
theorem ec47247_6126_1_3748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 291351122527125631104098140159)) ec47247_6126_1_1295) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_1295 Bool.true (nat_lit 291351122527125631104098140159) (ec47247_6126_1_3736 P)

omit hL in
theorem ec47247_6126_1_3751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_956 P) (ec47247_6126_1_893 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1679 ec47247_6126_1_1647) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3375 P (ec47247_6126_1_3393 P)

omit hL in
theorem ec47247_6126_1_3752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1679 ec47247_6126_1_1647) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3751 P (ec47247_6126_1_939 P)

omit hL in
theorem ec47247_6126_1_3767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2233 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2122 ec47247_6126_1_2233) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2122 ec47247_6126_1_2233 Bool.false Bool.false (ec47247_6126_1_3747 P)

omit hL in
theorem ec47247_6126_1_3771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_691 P)) (ec47247_6126_1_1227 ec47247_6126_1_219) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (Nat.add (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_1227 ec47247_6126_1_219) ec47247_6126_1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) s → @LE.le.{0} Real Real.instLE ec47247_6126_1_268 (ec47247_6126_1_691 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P) (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) ec47247_6126_1_268 (ec47247_6126_1_691 P) ec47247_6126_1_1291 (ec47247_6126_1_1227 ec47247_6126_1_219) (ec47247_6126_1_3724 P)

omit hL in
theorem ec47247_6126_1_3772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_6126_1_2106) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2106 Bool.false (nat_lit 1638399) (ec47247_6126_1_3752 P)

omit hL in
theorem ec47247_6126_1_3783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2112 ec47247_6126_1_2284) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2112 ec47247_6126_1_2284 Bool.false Bool.false (ec47247_6126_1_3772 P)

omit hL in
theorem ec47247_6126_1_3793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1237 P) (ec47247_6126_1_2087 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1690 ec47247_6126_1_1547) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3316 P (ec47247_6126_1_3552 P)

omit hL in
theorem ec47247_6126_1_3794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1608 ec47247_6126_1_2155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3529 P (ec47247_6126_1_3385 P)

omit hL in
theorem ec47247_6126_1_3795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1608 ec47247_6126_1_2155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3794 P (ec47247_6126_1_2037 P)

omit hL in
theorem ec47247_6126_1_3799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1237 P) (ec47247_6126_1_1135 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2130 ec47247_6126_1_1698) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3605 P (ec47247_6126_1_3266 P)

omit hL in
theorem ec47247_6126_1_3802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1389 ec47247_6126_1_1732) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3715 P (ec47247_6126_1_2936 P)

omit hL in
theorem ec47247_6126_1_3805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 19)) ec47247_6126_1_2277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2277 Bool.false (nat_lit 19) (ec47247_6126_1_3795 P)

omit hL in
theorem ec47247_6126_1_3816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1732 ec47247_6126_1_1291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3012 P (ec47247_6126_1_3724 P)

omit hL in
theorem ec47247_6126_1_3819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1526 ec47247_6126_1_1677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3630 P (ec47247_6126_1_3329 P)

omit hL in
theorem ec47247_6126_1_3820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1526 ec47247_6126_1_1677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3819 P (ec47247_6126_1_1606 P)

omit hL in
theorem ec47247_6126_1_3825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1768 P) (ec47247_6126_1_1714 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1729 ec47247_6126_1_2090) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3027 P (ec47247_6126_1_3737 P)

omit hL in
theorem ec47247_6126_1_3827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1729 ec47247_6126_1_2090) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3825 P (ec47247_6126_1_1709 P)

omit hL in
theorem ec47247_6126_1_3828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1580 ec47247_6126_1_1614) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3550 P (ec47247_6126_1_3487 P)

omit hL in
theorem ec47247_6126_1_3829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_6126_1_2071) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2071 Bool.false (nat_lit 1638399) (ec47247_6126_1_3820 P)

omit hL in
theorem ec47247_6126_1_3832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 59)) ec47247_6126_1_2262) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2262 Bool.false (nat_lit 59) (ec47247_6126_1_3827 P)

omit hL in
theorem ec47247_6126_1_3833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2084 ec47247_6126_1_2437) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2084 ec47247_6126_1_2437 Bool.false Bool.false (ec47247_6126_1_3829 P)

omit hL in
theorem ec47247_6126_1_3855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1484 ec47247_6126_1_1578) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3661 P (ec47247_6126_1_3527 P)

omit hL in
theorem ec47247_6126_1_3857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1783 P) ec47247_6126_1_792) (Nat.add ec47247_6126_1_1626 ec47247_6126_1_1337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3477 P (ec47247_6126_1_3713 P)

omit hL in
theorem ec47247_6126_1_3862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1416 ec47247_6126_1_1480) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3660 P (ec47247_6126_1_3574 P)

omit hL in
theorem ec47247_6126_1_3863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1416 ec47247_6126_1_1480) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3862 P (ec47247_6126_1_90 P)

omit hL in
theorem ec47247_6126_1_3870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 15794175999)) ec47247_6126_1_1967) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_1967 Bool.false (nat_lit 15794175999) (ec47247_6126_1_3863 P)

omit hL in
theorem ec47247_6126_1_3879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2715 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_691 P) (ec47247_6126_1_1455 P)) (Nat.add ec47247_6126_1_1385 ec47247_6126_1_1439) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3676 P (ec47247_6126_1_3601 P)

omit hL in
theorem ec47247_6126_1_3881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2061 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1992 ec47247_6126_1_2061) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_1992 ec47247_6126_1_2061 Bool.false Bool.true (ec47247_6126_1_3870 P)

omit hL in
theorem ec47247_6126_1_3887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1668 P) (ec47247_6126_1_1717 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1794 ec47247_6126_1_1942) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2728 P (ec47247_6126_1_1668 P) (ec47247_6126_1_1717 P) ec47247_6126_1_1794 ec47247_6126_1_1942 (ec47247_6126_1_2717 P ec47247_6126_1_1145 (ec47247_6126_1_1668 P) (ec47247_6126_1_2709 P) (ec47247_6126_1_2719 P)) (ec47247_6126_1_3879 P)

omit hL in
theorem ec47247_6126_1_3891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1296 ec47247_6126_1_1403) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3739 P (ec47247_6126_1_3631 P)

omit hL in
theorem ec47247_6126_1_3898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (Nat.add (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_1227 ec47247_6126_1_219) ec47247_6126_1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) s → @LE.le.{0} Real Real.instLE ec47247_6126_1_268 (ec47247_6126_1_691 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3771 P (ec47247_6126_1_3657 P)

omit hL in
theorem ec47247_6126_1_3899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (Nat.add (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) (Nat.mul (Nat.succ (nat_lit 59)) (Nat.add (ec47247_6126_1_1227 ec47247_6126_1_219) ec47247_6126_1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) s → @LE.le.{0} Real Real.instLE ec47247_6126_1_268 (ec47247_6126_1_691 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3898 P (nat_lit 59)

omit hL in
theorem ec47247_6126_1_3900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) s → @LE.le.{0} Real Real.instLE ec47247_6126_1_268 (ec47247_6126_1_691 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3899 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)) (Nat.add ec47247_6126_1_2747 ec47247_6126_1_2756) Bool.true → @LE.le.{0} Real Real.instLE ec47247_6126_1_268 (ec47247_6126_1_691 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3900 P Bool.true

omit hL in
theorem ec47247_6126_1_3903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_1783 P)) (ec47247_6126_1_1775 P ec47247_6126_1_268) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1657 ec47247_6126_1_2044) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3511 P (ec47247_6126_1_3816 P)

omit hL in
theorem ec47247_6126_1_3904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1341 ec47247_6126_1_1292) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3725 P (ec47247_6126_1_3722 P)

omit hL in
theorem ec47247_6126_1_3905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1341 ec47247_6126_1_1292) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3904 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hL in
theorem ec47247_6126_1_3907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 16383)) ec47247_6126_1_1867) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_1867 Bool.true (nat_lit 16383) (ec47247_6126_1_3905 P)

omit hL in
theorem ec47247_6126_1_3909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2157 ec47247_6126_1_2263) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3509 P (ec47247_6126_1_3832 P)

omit hL in
theorem ec47247_6126_1_3911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2306 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1901 ec47247_6126_1_2306) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_1901 ec47247_6126_1_2306 Bool.true Bool.true (ec47247_6126_1_3907 P)

omit hL in
theorem ec47247_6126_1_3922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_2087 P) (ec47247_6126_1_1951 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1529 ec47247_6126_1_1998) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3579 P (ec47247_6126_1_3857 P)

omit hL in
theorem ec47247_6126_1_3924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2112 ec47247_6126_1_2284) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3783 P (ec47247_6126_1_3805 P)

omit hL in
theorem ec47247_6126_1_3926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2435 ec47247_6126_1_2511) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2435 ec47247_6126_1_2511 Bool.false Bool.false (ec47247_6126_1_3924 P)

omit hL in
theorem ec47247_6126_1_3954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2084 ec47247_6126_1_2437) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3833 P (ec47247_6126_1_3909 P)

omit hL in
theorem ec47247_6126_1_3988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2435 ec47247_6126_1_2511) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3926 P (ec47247_6126_1_3954 P)

end

@[reducible] noncomputable def ec47247_6950_1_464 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_459

@[reducible] noncomputable def ec47247_6950_1_466 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_459

@[reducible] noncomputable def ec47247_6950_1_528 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_119

@[reducible] noncomputable def ec47247_6950_1_549 :
    Nat :=
  Nat.mul (nat_lit 3) ec47247_6950_1_528

@[reducible] noncomputable def ec47247_6950_1_576 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_299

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
@[reducible] noncomputable def ec91734_3117_1_809 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_570

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


