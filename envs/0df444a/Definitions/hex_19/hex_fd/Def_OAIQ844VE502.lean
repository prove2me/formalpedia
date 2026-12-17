-- Prove2me | Definitions.hex_19.hex_fd.Def_OAIQ844VE502
-- name    : OAIQ844VE502
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:52:40.22799+00:00
-- url     : https://prove2.me/theorems/19fd454e-dfd6-59d4-88c3-b0eacde98b4c
-- title:
--   Definitions bundle OAIQ844VE502 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 239 declarations of OpenAI's Lean: 232 definitions and 7 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_0`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1019`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1045`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1069`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1093`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1095`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1268`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1277`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1288`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1317`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1342`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1351`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1355` and 192 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE496`, `OAIQ844VE497` and `OAIQ844VE501` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE509`, `OAIQ844VE510`, `OAIQ844VE511`, `OAIQ844VE512`, `OAIQ844VE513` and `OAIQ844VE514`.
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
import Definitions.hex_12.hex_52.Def_OAIQ844VE496
import Definitions.hex_c5.hex_4c.Def_OAIQ844VE497
import Definitions.hex_d1.hex_ea.Def_OAIQ844VE501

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
@[reducible] noncomputable def ec85815_5526_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_5526_1_56

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_5526_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_37

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec85815_5526_1_16

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) ec85815_5526_1_24

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec85815_5526_1_52

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_5526_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_5526_1_23

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec85815_5526_1_39

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_6

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec85815_5526_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_5526_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec85815_5526_1_15

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_5526_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec85815_5526_1_55

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec85815_5526_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec85815_5526_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec85815_5526_1_96

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_5526_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_102

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_100

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec85815_5526_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_5526_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_114

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec85815_5526_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_84

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec85815_5526_1_105

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_5526_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_5526_1_95

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_5526_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_172

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec85815_5526_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_162

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec85815_5526_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_5526_1_185

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_274

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_273

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_254

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_344

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_319

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_308

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_353

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_391

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_411

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_400

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_416

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_459

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_441

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_444

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_545 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_379 (ec85815_5526_1_145 P C) ec85815_5526_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_123 (ec85815_5526_1_167 P) ec85815_5526_1_340

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec85815_5526_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) ec85815_5526_1_52 ec85815_5526_1_204 ec85815_5526_1_346

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_556 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_42 ec85815_5526_1_204 ec85815_5526_1_317

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_557 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_528 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_5526_1_121 (ec85815_5526_1_475 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_529 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_562 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec85815_5526_1_529 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_565 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_537 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_576 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_545 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_603 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 ec85815_5526_1_485 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_606 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 ec85815_5526_1_487 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_611 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_174 (ec85815_5526_1_481 f) (ec85815_5526_1_75 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_617 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_511 P) ec85815_5526_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_620 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5526_1_606 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_633 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 ec85815_5526_1_527 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_635 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_620 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_636 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_611 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_102 ec85815_5526_1_70 ec85815_5526_1_517

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 ec85815_5526_1_533 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_5526_1_95) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec85815_5526_1_95 ec85815_5526_1_65 ec85815_5526_1_508

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 ec85815_5526_1_536 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_645 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec85815_5526_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) ec85815_5526_1_105 ec85815_5526_1_79 ec85815_5526_1_514

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_647 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 ec85815_5526_1_534 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_5526_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec85815_5526_1_90 ec85815_5526_1_66 ec85815_5526_1_513

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 ec85815_5526_1_532 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_653 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5526_1_650 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_655 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5526_1_633 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_656 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5526_1_647 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_658 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5526_1_644 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_664 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5526_1_638 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_671 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_235 (ec85815_5526_1_108 P) ec85815_5526_1_482

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_664 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_682 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_342 P (ec85815_5526_1_551 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_683 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_658 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_684 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 (ec85815_5526_1_108 P) ec85815_5526_1_530

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_656 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_653 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_687 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec85815_5526_1_491) (ec85815_5526_1_145 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_689 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5526_1_671 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_691 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_655 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_697 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_179 (ec85815_5526_1_103 P) (ec85815_5526_1_539 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_701 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_684 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_705 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_689 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_707 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_5526_1_684 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_708 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_684 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_716 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec85815_5526_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec85815_5526_1_55 ec85815_5526_1_519 ec85815_5526_1_328

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_5526_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec85815_5526_1_19 ec85815_5526_1_519 ec85815_5526_1_316

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_37 ec85815_5526_1_519 ec85815_5526_1_331

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_725 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_26 ec85815_5526_1_519 ec85815_5526_1_324

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_727 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec85815_5526_1_708 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_729 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_708 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_730 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_5526_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec85815_5526_1_56 (ec85815_5526_1_529 P) ec85815_5526_1_348

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_731 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_123 (ec85815_5526_1_529 P) ec85815_5526_1_340

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_733 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_691 P) (ec85815_5526_1_78 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_738 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_685 P) (ec85815_5526_1_78 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_754 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_756 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 (ec85815_5526_1_664 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_757 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_188 (ec85815_5526_1_687 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_758 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_5526_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_5526_1_36 ec85815_5526_1_581 ec85815_5526_1_339

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_760 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_773 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_174 (ec85815_5526_1_655 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_781 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_766 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_782 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_48) :=
  ec85815_5526_1_119 ec85815_5526_1_594 ec85815_5526_1_357

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_783 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_773 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_788 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_756 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_792 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_270 (ec85815_5526_1_682 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_797 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_760 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_800 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_807 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_268 (ec85815_5526_1_697 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_811 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_701 P) ec85815_5526_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_812 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_5526_1_185) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec85815_5526_1_185 ec85815_5526_1_71 ec85815_5526_1_641

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_821 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_174 (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_830 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_188 (ec85815_5526_1_467 m ν) (ec85815_5526_1_528 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_845 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_821 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec85815_5526_1_96) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec85815_5526_1_96 ec85815_5526_1_519 ec85815_5526_1_516

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_851 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_115 ec85815_5526_1_519 ec85815_5526_1_507

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_853 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_5526_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec85815_5526_1_83 ec85815_5526_1_519 ec85815_5526_1_510

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_854 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_5526_1_111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec85815_5526_1_111 ec85815_5526_1_71 ec85815_5526_1_717

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_856 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_862 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec85815_5526_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec85815_5526_1_15 (ec85815_5526_1_684 P) (ec85815_5526_1_295 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_865 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_342 P (ec85815_5526_1_731 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_875 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_98 ec85815_5526_1_519 (ec85815_5526_1_531 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_876 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_5526_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec85815_5526_1_80 (ec85815_5526_1_103 P) (ec85815_5526_1_730 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_879 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) ec85815_5526_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) ec85815_5526_1_24 (ec85815_5526_1_684 P) ec85815_5526_1_305

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_894 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec85815_5526_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) ec85815_5526_1_16 (ec85815_5526_1_708 P) ec85815_5526_1_313

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_895 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_896 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec85815_5526_1_89) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) ec85815_5526_1_89 ec85815_5526_1_519 ec85815_5526_1_554

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_897 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec85815_5526_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) ec85815_5526_1_0 (ec85815_5526_1_708 P) ec85815_5526_1_334

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_914 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_174 (ec85815_5526_1_773 P) (ec85815_5526_1_145 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_916 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_93) :=
  ec85815_5526_1_179 ec85815_5526_1_65 ec85815_5526_1_782

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_917 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_174 (ec85815_5526_1_756 P) (ec85815_5526_1_145 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_922 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_924 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_935 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_917 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_937 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_914 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_941 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec85815_5526_1_107 (ec85815_5526_1_862 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_961 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_179 (ec85815_5526_1_152 P) ec85815_5526_1_782

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_964 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_974 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec85815_5526_1_86 (ec85815_5526_1_879 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_975 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_989 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_270 (ec85815_5526_1_865 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_991 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_937 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1019 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_174 (ec85815_5526_1_829 f) (ec85815_5526_1_145 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1020 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1039 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_159) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_159 ec85815_5526_1_519 ec85815_5526_1_637

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1042 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_188 (ec85815_5526_1_914 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1045 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_1019 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1046 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_165) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_165 ec85815_5526_1_79 ec85815_5526_1_851

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1057 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec85815_5526_1_268 ec85815_5526_1_916

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1060 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec85815_5526_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) ec85815_5526_1_85 ec85815_5526_1_79 (ec85815_5526_1_894 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1069 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_924 P C ec85815_5526_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1074 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_114 (ec85815_5526_1_511 P) ec85815_5526_1_725

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1075 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_84 (ec85815_5526_1_511 P) ec85815_5526_1_722

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1093 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_268 (ec85815_5526_1_961 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1095 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_174 (ec85815_5526_1_1019 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_178) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_178 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1075 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_172 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1074 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1169 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_757 P C (ec85815_5526_1_687 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_264) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_264 ec85815_5526_1_70 ec85815_5526_1_1046

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_256) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_256 ec85815_5526_1_66 ec85815_5526_1_1039

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec85815_5526_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) ec85815_5526_1_163 (ec85815_5526_1_167 P) (ec85815_5526_1_1060 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1222 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_100 (ec85815_5526_1_914 P C) ec85815_5526_1_556

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1247 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_353) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1174

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec85815_5526_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) ec85815_5526_1_120 (ec85815_5526_1_684 P) (ec85815_5526_1_897 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1277 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_162 (ec85815_5526_1_681 P) (ec85815_5526_1_875 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1288 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec85815_5526_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) ec85815_5526_1_153 (ec85815_5526_1_708 P) ec85815_5526_1_896

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec85815_5526_1_177 (ec85815_5526_1_1268 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1342 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_1095 P C f (ec85815_5526_1_760 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1355 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_273) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_273 (ec85815_5526_1_529 P) (ec85815_5526_1_1161 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1357 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_274) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_274 (ec85815_5526_1_78 P) (ec85815_5526_1_1277 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1359 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_308) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_308 (ec85815_5526_1_511 P) ec85815_5526_1_1175

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1372 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_1342 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1399 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_1042 P C (ec85815_5526_1_914 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_319) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_319 (ec85815_5526_1_103 P) (ec85815_5526_1_1355 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_400) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_400 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1359 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1443 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_318 (ec85815_5526_1_108 P) (ec85815_5526_1_1357 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_411) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_411 (ec85815_5526_1_529 P) (ec85815_5526_1_1254 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1503 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_254 (ec85815_5526_1_914 P C) (ec85815_5526_1_1163 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1511 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_416) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_416 (ec85815_5526_1_50 f) (ec85815_5526_1_1443 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1524 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_441) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_441 (ec85815_5526_1_103 P) (ec85815_5526_1_1452 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1550 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_459) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_459 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1511 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1566 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_344) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_344 (ec85815_5526_1_467 m ν) (ec85815_5526_1_1503 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1583 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_1042 P C (ec85815_5526_1_1399 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1603 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_444) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_444 (ec85815_5526_1_760 P) (ec85815_5526_1_1442 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1608 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_392 (ec85815_5526_1_845 P C) (ec85815_5526_1_1441 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_474) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_474 (ec85815_5526_1_705 P) (ec85815_5526_1_1524 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1647 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_391 (ec85815_5526_1_529 P) (ec85815_5526_1_1566 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1652 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_161 (ec85815_5526_1_1399 P C) (ec85815_5526_1_1222 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1684 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_238 (ec85815_5526_1_78 P) (ec85815_5526_1_1652 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1691 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_432) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_432 (ec85815_5526_1_103 P) (ec85815_5526_1_1647 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1696 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_477) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_477 (ec85815_5526_1_603 P) (ec85815_5526_1_1603 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1703 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_466) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_466 (ec85815_5526_1_937 P C) (ec85815_5526_1_1550 P C f i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
theorem ec27420_3653_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) ec27420_3653_1_11 ec27420_3653_1_113 → @Eq.{1} Real ec27420_3653_1_11 ec27420_3653_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_109 ec27420_3653_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P ec27420_3653_1_58 ec27420_3653_1_11 ec27420_3653_1_109 ec27420_3653_1_113 (ec27420_3653_1_311 P)

omit hy in
theorem ec27420_3653_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec27420_3653_1_11 ec27420_3653_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_109 ec27420_3653_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_321 P (ec27420_3653_1_305 P)

omit hy in
theorem ec27420_3653_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_109 ec27420_3653_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_363 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hy in
theorem ec27420_3653_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) ec27420_3653_1_8 ec27420_3653_1_104 → @Eq.{1} Real ec27420_3653_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27420_3653_1_22 ec27420_3653_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_170 ec27420_3653_1_104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27420_3653_1_22 ec27420_3653_1_12) ec27420_3653_1_8 ec27420_3653_1_170 ec27420_3653_1_104 (ec27420_3653_1_362 P)

omit hy in
theorem ec27420_3653_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec27420_3653_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27420_3653_1_22 ec27420_3653_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_170 ec27420_3653_1_104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_366 P (ec27420_3653_1_315 P)

omit hy in
theorem ec27420_3653_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_170 ec27420_3653_1_104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_382 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hy in
theorem ec27420_3653_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ (nat_lit 98303999)) ec27420_3653_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_235 P ec27420_3653_1_195 Bool.false (nat_lit 98303999) (ec27420_3653_1_383 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


