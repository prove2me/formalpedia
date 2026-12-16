-- Prove2me | Definitions.hex_c9.hex_4a.Def_OAIQ844VE121
-- name    : OAIQ844VE121
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:31:30.872763+00:00
-- url     : https://prove2.me/theorems/c94a988e-891d-5da8-9e49-673d8fc74abd
-- title:
--   Definitions bundle OAIQ844VE121 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 718 declarations of OpenAI's Lean: 403 definitions and 315 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_185` and 363 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_AsymptoticEstimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/AsymptoticEstimates.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE086` and `OAIQ844VE098` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE139`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_d7.hex_7c.Def_OAIQ844VE098

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size estimates at large degree

For fixed parameters and polynomial size bounds, the budget `ζ T H` eventually
dominates the logarithmic size of every marked tensor layout. The sum of the
logarithms of the simulation moduli eventually exceeds the height allowance
for one distinguished probe.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Filter
open Fintype (card)
open Real (exp log)

variable (P : ProbeParameters)

lemma count : card (Helper P) = P.σ.N - 1 := by
  change card {i // ¬ i = P.star} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

theorem ec4604_2880_1_17 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.one_le_nB (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_2880_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_63

@[reducible] noncomputable def ec4604_2880_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_43

@[reducible] noncomputable def ec4604_2880_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_45

@[reducible] noncomputable def ec4604_2880_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_63

@[reducible] noncomputable def ec4604_2880_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_43

@[reducible] noncomputable def ec4604_2880_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_45

@[reducible] noncomputable def ec4604_2880_1_83 :
    Nat :=
  ec4604_2880_1_71 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_85 :
    Nat :=
  ec4604_2880_1_73 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_86 :
    Nat :=
  ec4604_2880_1_78 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_93 :
    Nat :=
  ec4604_2880_1_65 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_98 :
    Nat :=
  ec4604_2880_1_79 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_102 :
    Nat :=
  ec4604_2880_1_69 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_89

@[reducible] noncomputable def ec4604_2880_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_100

@[reducible] noncomputable def ec4604_2880_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_91

@[reducible] noncomputable def ec4604_2880_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_97

@[reducible] noncomputable def ec4604_2880_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_95

@[reducible] noncomputable def ec4604_2880_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_99

@[reducible] noncomputable def ec4604_2880_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_99

@[reducible] noncomputable def ec4604_2880_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_89

@[reducible] noncomputable def ec4604_2880_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_97

@[reducible] noncomputable def ec4604_2880_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_95

@[reducible] noncomputable def ec4604_2880_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_91

@[reducible] noncomputable def ec4604_2880_1_131 :
    Nat :=
  ec4604_2880_1_69 ec4604_2880_1_31

@[reducible] noncomputable def ec4604_2880_1_132 :
    Nat :=
  ec4604_2880_1_65 ec4604_2880_1_18

@[reducible] noncomputable def ec4604_2880_1_133 :
    Nat :=
  ec4604_2880_1_104 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_136 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_83

@[reducible] noncomputable def ec4604_2880_1_137 :
    Nat :=
  ec4604_2880_1_123 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_139 :
    Nat :=
  ec4604_2880_1_127 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_140 :
    Nat :=
  Nat.mul (nat_lit 64487423) ec4604_2880_1_85

@[reducible] noncomputable def ec4604_2880_1_143 :
    Nat :=
  ec4604_2880_1_129 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_144 :
    Nat :=
  ec4604_2880_1_109 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_145 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_98

@[reducible] noncomputable def ec4604_2880_1_147 :
    Nat :=
  ec4604_2880_1_79 ec4604_2880_1_1

@[reducible] noncomputable def ec4604_2880_1_148 :
    Nat :=
  ec4604_2880_1_111 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_149 :
    Nat :=
  ec4604_2880_1_128 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_152 :
    Nat :=
  ec4604_2880_1_122 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_153 :
    Nat :=
  ec4604_2880_1_115 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_154 :
    Nat :=
  Nat.mul (nat_lit 70) ec4604_2880_1_86

@[reducible] noncomputable def ec4604_2880_1_163 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_93

theorem ec4604_2880_1_165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) (ec4604_2880_1_12 P) ec4604_2880_1_60)) (@Max.max.{0} Real Real.instMax (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@Nat.cast.{0} Real Real.instNatCast (ec4604_2880_1_12 P)) (@Nat.cast.{0} Real Real.instNatCast ec4604_2880_1_60)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_sub (ec4604_2880_1_12 P) ec4604_2880_1_60

@[reducible] noncomputable def ec4604_2880_1_167 :
    Nat :=
  ec4604_2880_1_124 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_168 :
    Nat :=
  ec4604_2880_1_78 ec4604_2880_1_31

@[reducible] noncomputable def ec4604_2880_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_161

@[reducible] noncomputable def ec4604_2880_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_160

@[reducible] noncomputable def ec4604_2880_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_151

@[reducible] noncomputable def ec4604_2880_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_160

@[reducible] noncomputable def ec4604_2880_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_161

@[reducible] noncomputable def ec4604_2880_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_151

@[reducible] noncomputable def ec4604_2880_1_177 :
    Nat :=
  Nat.mul (nat_lit 1000) ec4604_2880_1_148

@[reducible] noncomputable def ec4604_2880_1_181 :
    Nat :=
  ec4604_2880_1_123 ec4604_2880_1_28

@[reducible] noncomputable def ec4604_2880_1_185 :
    Nat :=
  Nat.mul (nat_lit 64487423) ec4604_2880_1_153

@[reducible] noncomputable def ec4604_2880_1_186 :
    Nat :=
  ec4604_2880_1_109 ec4604_2880_1_2

@[reducible] noncomputable def ec4604_2880_1_187 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_139

@[reducible] noncomputable def ec4604_2880_1_188 :
    Nat :=
  ec4604_2880_1_129 ec4604_2880_1_2

@[reducible] noncomputable def ec4604_2880_1_196 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_2880_1_131

@[reducible] noncomputable def ec4604_2880_1_197 :
    Nat :=
  ec4604_2880_1_175 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_200 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_149

@[reducible] noncomputable def ec4604_2880_1_203 :
    Nat :=
  ec4604_2880_1_170 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_204 :
    Nat :=
  ec4604_2880_1_122 ec4604_2880_1_28

@[reducible] noncomputable def ec4604_2880_1_208 :
    Nat :=
  ec4604_2880_1_115 ec4604_2880_1_6

@[reducible] noncomputable def ec4604_2880_1_209 :
    Nat :=
  ec4604_2880_1_171 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_210 :
    Nat :=
  ec4604_2880_1_127 ec4604_2880_1_10

@[reducible] noncomputable def ec4604_2880_1_211 :
    Nat :=
  ec4604_2880_1_104 ec4604_2880_1_16

@[reducible] noncomputable def ec4604_2880_1_212 :
    Nat :=
  ec4604_2880_1_174 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_213 :
    Nat :=
  ec4604_2880_1_172 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_215 :
    Nat :=
  Nat.mul (nat_lit 9993) ec4604_2880_1_137

@[reducible] noncomputable def ec4604_2880_1_216 :
    Nat :=
  ec4604_2880_1_176 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_220 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575)) ec4604_2880_1_145

@[reducible] noncomputable def ec4604_2880_1_222 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 64487422)) ec4604_2880_1_163

@[reducible] noncomputable def ec4604_2880_1_224 :
    Nat :=
  ec4604_2880_1_123 ec4604_2880_1_42

@[reducible] noncomputable def ec4604_2880_1_225 :
    Nat :=
  Nat.mul (nat_lit 64487424) ec4604_2880_1_216

@[reducible] noncomputable def ec4604_2880_1_226 :
    Nat :=
  ec4604_2880_1_170 ec4604_2880_1_33

@[reducible] noncomputable def ec4604_2880_1_229 :
    Nat :=
  ec4604_2880_1_171 ec4604_2880_1_5

@[reducible] noncomputable def ec4604_2880_1_230 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2880_1_204

@[reducible] noncomputable def ec4604_2880_1_231 :
    Nat :=
  ec4604_2880_1_111 ec4604_2880_1_61

@[reducible] noncomputable def ec4604_2880_1_232 :
    Nat :=
  ec4604_2880_1_172 ec4604_2880_1_29

@[reducible] noncomputable def ec4604_2880_1_233 :
    Nat :=
  ec4604_2880_1_174 ec4604_2880_1_5

@[reducible] noncomputable def ec4604_2880_1_234 :
    Nat :=
  Nat.mul (nat_lit 7) ec4604_2880_1_203

@[reducible] noncomputable def ec4604_2880_1_235 :
    Nat :=
  ec4604_2880_1_104 ec4604_2880_1_44

@[reducible] noncomputable def ec4604_2880_1_237 :
    Nat :=
  ec4604_2880_1_175 ec4604_2880_1_33

@[reducible] noncomputable def ec4604_2880_1_238 :
    Nat :=
  ec4604_2880_1_124 ec4604_2880_1_44

@[reducible] noncomputable def ec4604_2880_1_239 :
    Nat :=
  Nat.mul (nat_lit 9993) ec4604_2880_1_197

@[reducible] noncomputable def ec4604_2880_1_241 :
    Nat :=
  ec4604_2880_1_122 ec4604_2880_1_42

@[reducible] noncomputable def ec4604_2880_1_242 :
    Nat :=
  ec4604_2880_1_128 ec4604_2880_1_53

@[reducible] noncomputable def ec4604_2880_1_243 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_203

@[reducible] noncomputable def ec4604_2880_1_245 :
    Nat :=
  ec4604_2880_1_127 ec4604_2880_1_61

@[reducible] noncomputable def ec4604_2880_1_246 :
    Nat :=
  Nat.mul (nat_lit 1000) ec4604_2880_1_186

@[reducible] noncomputable def ec4604_2880_1_248 :
    Nat :=
  ec4604_2880_1_129 ec4604_2880_1_59

@[reducible] noncomputable def ec4604_2880_1_249 :
    Nat :=
  ec4604_2880_1_176 ec4604_2880_1_29

@[reducible] noncomputable def ec4604_2880_1_251 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 64487421)) ec4604_2880_1_200

@[reducible] noncomputable def ec4604_2880_1_252 :
    Nat :=
  ec4604_2880_1_174 ec4604_2880_1_49

@[reducible] noncomputable def ec4604_2880_1_253 :
    Nat :=
  ec4604_2880_1_176 ec4604_2880_1_55

@[reducible] noncomputable def ec4604_2880_1_254 :
    Nat :=
  ec4604_2880_1_175 ec4604_2880_1_46

@[reducible] noncomputable def ec4604_2880_1_255 :
    Nat :=
  ec4604_2880_1_170 ec4604_2880_1_46

@[reducible] noncomputable def ec4604_2880_1_256 :
    Nat :=
  ec4604_2880_1_171 ec4604_2880_1_49

@[reducible] noncomputable def ec4604_2880_1_258 :
    Nat :=
  Nat.mul (nat_lit 7) ec4604_2880_1_229

@[reducible] noncomputable def ec4604_2880_1_262 :
    Nat :=
  Nat.add ec4604_2880_1_237 (nat_lit 0)

@[reducible] noncomputable def ec4604_2880_1_264 :
    Nat :=
  ec4604_2880_1_172 ec4604_2880_1_55

@[reducible] noncomputable def ec4604_2880_1_265 :
    Nat :=
  Nat.mul (nat_lit 1000) ec4604_2880_1_233

@[reducible] noncomputable def ec4604_2880_1_266 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2880_1_231

theorem ec4604_2880_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (ec4604_2880_1_77 P) ec4604_2880_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_77 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2880_1_113)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec4604_2880_1_77 P) ec4604_2880_1_113

@[reducible] noncomputable def ec4604_2880_1_270 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 95449)) ec4604_2880_1_243

@[reducible] noncomputable def ec4604_2880_1_271 :
    Nat :=
  ec4604_2880_1_174 ec4604_2880_1_84

@[reducible] noncomputable def ec4604_2880_1_272 :
    Nat :=
  Nat.mul (nat_lit 64) ec4604_2880_1_255

@[reducible] noncomputable def ec4604_2880_1_274 :
    Nat :=
  ec4604_2880_1_170 ec4604_2880_1_81

@[reducible] noncomputable def ec4604_2880_1_275 :
    Nat :=
  ec4604_2880_1_171 ec4604_2880_1_84

@[reducible] noncomputable def ec4604_2880_1_277 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2880_1_254

@[reducible] noncomputable def ec4604_2880_1_278 :
    Nat :=
  Nat.mul (nat_lit 1) ec4604_2880_1_256

@[reducible] noncomputable def ec4604_2880_1_279 :
    Nat :=
  ec4604_2880_1_172 ec4604_2880_1_82

@[reducible] noncomputable def ec4604_2880_1_280 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2880_1_252

@[reducible] noncomputable def ec4604_2880_1_284 :
    Nat :=
  ec4604_2880_1_14 ec4604_2880_1_262

@[reducible] noncomputable def ec4604_2880_1_285 :
    Nat :=
  Nat.add ec4604_2880_1_140 ec4604_2880_1_132

@[reducible] noncomputable def ec4604_2880_1_288 :
    Nat :=
  Nat.add ec4604_2880_1_136 ec4604_2880_1_147

@[reducible] noncomputable def ec4604_2880_1_292 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2880_1_274

@[reducible] noncomputable def ec4604_2880_1_298 :
    Nat :=
  Nat.add ec4604_2880_1_144 ec4604_2880_1_188

@[reducible] noncomputable def ec4604_2880_1_299 :
    Nat :=
  Nat.add ec4604_2880_1_208 ec4604_2880_1_149

theorem ec4604_2880_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2880_1_295 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec4604_2880_1_295 P))) (ec4604_2880_1_295 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec4604_2880_1_295 P)

@[reducible] noncomputable def ec4604_2880_1_305 :
    Nat :=
  Nat.add ec4604_2880_1_211 ec4604_2880_1_167

theorem ec4604_2880_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2880_1_295 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_304 P).1

theorem ec4604_2880_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec4604_2880_1_295 P))) (ec4604_2880_1_295 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_304 P).2

theorem ec4604_2880_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_2880_1_313 P) → @LE.le.{0} Real Real.instLE y (ec4604_2880_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec4604_2880_1_313 P)

theorem ec4604_2880_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_2880_1_313 P) (ec4604_2880_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec4604_2880_1_313 P)

theorem ec4604_2880_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_2880_1_313 P) → @LE.le.{0} Real Real.instLE x (ec4604_2880_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec4604_2880_1_313 P)

@[reducible] noncomputable def ec4604_2880_1_323 :
    Nat :=
  Nat.add ec4604_2880_1_210 ec4604_2880_1_187

@[reducible] noncomputable def ec4604_2880_1_327 :
    Nat :=
  Nat.add ec4604_2880_1_133 ec4604_2880_1_238

theorem ec4604_2880_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec4604_2880_1_313 P)

@[reducible] noncomputable def ec4604_2880_1_330 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec4604_2880_1_298

theorem ec4604_2880_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_313 P) → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_313 P) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_313 P)

theorem ec4604_2880_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) n x → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_313 P) x :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec4604_2880_1_313 P)

theorem ec4604_2880_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec4604_2880_1_313 P) → And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec4604_2880_1_313 P)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec4604_2880_1_313 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec4604_2880_1_313 P) (nat_lit 1048576)

@[reducible] noncomputable def ec4604_2880_1_341 :
    Nat :=
  Nat.add ec4604_2880_1_215 ec4604_2880_1_230

@[reducible] noncomputable def ec4604_2880_1_342 :
    Nat :=
  Nat.add ec4604_2880_1_249 ec4604_2880_1_213

@[reducible] noncomputable def ec4604_2880_1_345 :
    Nat :=
  Nat.add ec4604_2880_1_185 ec4604_2880_1_242

@[reducible] noncomputable def ec4604_2880_1_346 :
    Nat :=
  Nat.add ec4604_2880_1_181 ec4604_2880_1_241

@[reducible] noncomputable def ec4604_2880_1_347 :
    Nat :=
  Nat.add ec4604_2880_1_177 ec4604_2880_1_245

@[reducible] noncomputable def ec4604_2880_1_351 :
    Nat :=
  Nat.add ec4604_2880_1_246 ec4604_2880_1_248

@[reducible] noncomputable def ec4604_2880_1_355 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec4604_2880_1_347

@[reducible] noncomputable def ec4604_2880_1_357 :
    Nat :=
  ec4604_2880_1_20 ec4604_2880_1_346

theorem ec4604_2880_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_297 P) (@Max.max.{0} Real Real.instMax (ec4604_2880_1_297 P) ec4604_2880_1_72)) (And (@LE.le.{0} Real Real.instLE ec4604_2880_1_72 (@Max.max.{0} Real Real.instMax (ec4604_2880_1_297 P) ec4604_2880_1_72)) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_297 P) ec4604_2880_1_72 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec4604_2880_1_297 P) ec4604_2880_1_72) ec4604_2880_1_72) (@LE.le.{0} Real Real.instLE ec4604_2880_1_72 (ec4604_2880_1_297 P) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec4604_2880_1_297 P) ec4604_2880_1_72) (ec4604_2880_1_297 P)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec4604_2880_1_297 P) ec4604_2880_1_72

theorem ec4604_2880_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_2880_1_297 P) (@Max.max.{0} Real Real.instMax (ec4604_2880_1_297 P) ec4604_2880_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_360 P).1

theorem ec4604_2880_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2880_1_359 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec4604_2880_1_359 P))) (ec4604_2880_1_359 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec4604_2880_1_359 P)

@[reducible] noncomputable def ec4604_2880_1_366 :
    Nat :=
  Nat.add ec4604_2880_1_209 ec4604_2880_1_278

@[reducible] noncomputable def ec4604_2880_1_368 :
    Nat :=
  Nat.add ec4604_2880_1_253 ec4604_2880_1_232

@[reducible] noncomputable def ec4604_2880_1_369 :
    Nat :=
  Nat.add ec4604_2880_1_225 ec4604_2880_1_264

theorem ec4604_2880_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec4604_2880_1_359 P))) (ec4604_2880_1_359 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_365 P).2

theorem ec4604_2880_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2880_1_359 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_365 P).1

@[reducible] noncomputable def ec4604_2880_1_376 :
    Nat :=
  Nat.add ec4604_2880_1_277 ec4604_2880_1_234

theorem ec4604_2880_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2880_1_375 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec4604_2880_1_375 P))) (ec4604_2880_1_375 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec4604_2880_1_375 P)

@[reducible] noncomputable def ec4604_2880_1_386 :
    Nat :=
  Nat.add ec4604_2880_1_265 ec4604_2880_1_275

@[reducible] noncomputable def ec4604_2880_1_388 :
    Nat :=
  Nat.add ec4604_2880_1_239 ec4604_2880_1_292

@[reducible] noncomputable def ec4604_2880_1_389 :
    Nat :=
  Nat.add ec4604_2880_1_280 ec4604_2880_1_258

@[reducible] noncomputable def ec4604_2880_1_392 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec4604_2880_1_376

@[reducible] noncomputable def ec4604_2880_1_397 :
    Nat :=
  Nat.add ec4604_2880_1_305 ec4604_2880_1_238

@[reducible] noncomputable def ec4604_2880_1_400 :
    Nat :=
  ec4604_2880_1_20 ec4604_2880_1_386

@[reducible] noncomputable def ec4604_2880_1_402 :
    Nat :=
  ec4604_2880_1_20 ec4604_2880_1_388

@[reducible] noncomputable def ec4604_2880_1_403 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_393

@[reducible] noncomputable def ec4604_2880_1_405 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_396

@[reducible] noncomputable def ec4604_2880_1_406 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_396

@[reducible] noncomputable def ec4604_2880_1_410 :
    Nat :=
  ec4604_2880_1_406 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_411 :
    Nat :=
  ec4604_2880_1_403 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_414 :
    Nat :=
  ec4604_2880_1_405 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_418 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_414

@[reducible] noncomputable def ec4604_2880_1_420 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4604_2880_1_410

@[reducible] noncomputable def ec4604_2880_1_423 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_411

@[reducible] noncomputable def ec4604_2880_1_426 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_15

@[reducible] noncomputable def ec4604_2880_1_427 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_414

@[reducible] noncomputable def ec4604_2880_1_433 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_15

@[reducible] noncomputable def ec4604_2880_1_435 :
    Nat :=
  Nat.add ec4604_2880_1_266 ec4604_2880_1_323

@[reducible] noncomputable def ec4604_2880_1_436 :
    Nat :=
  Nat.add ec4604_2880_1_345 ec4604_2880_1_251

@[reducible] noncomputable def ec4604_2880_1_440 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_62

@[reducible] noncomputable def ec4604_2880_1_441 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_62

@[reducible] noncomputable def ec4604_2880_1_443 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_438

@[reducible] noncomputable def ec4604_2880_1_446 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_438

@[reducible] noncomputable def ec4604_2880_1_447 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 43556142965880026611607527793020388769775)) ec4604_2880_1_418

@[reducible] noncomputable def ec4604_2880_1_450 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_90

@[reducible] noncomputable def ec4604_2880_1_452 :
    Nat :=
  ec4604_2880_1_446 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_453 :
    Nat :=
  ec4604_2880_1_443 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_454 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_90

theorem ec4604_2880_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P) ec4604_2880_1_63 (ec4604_2880_1_416 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P)

theorem ec4604_2880_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412

theorem ec4604_2880_1_460 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412 ec4604_2880_1_43 ec4604_2880_1_412 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412

theorem ec4604_2880_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_63 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P)

theorem ec4604_2880_1_465 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412

theorem ec4604_2880_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_63 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P)

@[reducible] noncomputable def ec4604_2880_1_469 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2880_1_452

theorem ec4604_2880_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_45 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P)

@[reducible] noncomputable def ec4604_2880_1_471 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_158

@[reducible] noncomputable def ec4604_2880_1_472 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_32

@[reducible] noncomputable def ec4604_2880_1_474 :
    Nat :=
  Nat.mul (nat_lit 70) ec4604_2880_1_452

theorem ec4604_2880_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P) ec4604_2880_1_45 (ec4604_2880_1_417 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P)

theorem ec4604_2880_1_477 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_2880_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_2880_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4604_2880_1_461

@[reducible] noncomputable def ec4604_2880_1_478 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_32

theorem ec4604_2880_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_464 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_464 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_464 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_464 P)

theorem ec4604_2880_1_481 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_2880_1_461 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_2880_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4604_2880_1_461

@[reducible] noncomputable def ec4604_2880_1_482 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_158

theorem ec4604_2880_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_45 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P)

theorem ec4604_2880_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262406148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262406148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_97 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)

theorem ec4604_2880_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) ec4604_2880_1_97 (ec4604_2880_1_407 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)

theorem ec4604_2880_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262406148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262406148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)

theorem ec4604_2880_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262406148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262406148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_97 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)

@[reducible] noncomputable def ec4604_2880_1_492 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_482

theorem ec4604_2880_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_485 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_485 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_485 P)

@[reducible] noncomputable def ec4604_2880_1_494 :
    Nat :=
  Nat.add ec4604_2880_1_271 ec4604_2880_1_366

@[reducible] noncomputable def ec4604_2880_1_495 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_218

@[reducible] noncomputable def ec4604_2880_1_496 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_58

@[reducible] noncomputable def ec4604_2880_1_497 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_218

@[reducible] noncomputable def ec4604_2880_1_501 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_58

@[reducible] noncomputable def ec4604_2880_1_503 :
    Nat :=
  Nat.add ec4604_2880_1_368 ec4604_2880_1_279

@[reducible] noncomputable def ec4604_2880_1_506 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2880_1_471

@[reducible] noncomputable def ec4604_2880_1_507 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15026509)) ec4604_2880_1_469

@[reducible] noncomputable def ec4604_2880_1_508 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_244

@[reducible] noncomputable def ec4604_2880_1_510 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_497

@[reducible] noncomputable def ec4604_2880_1_511 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_236

@[reducible] noncomputable def ec4604_2880_1_513 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_88

@[reducible] noncomputable def ec4604_2880_1_514 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_244

@[reducible] noncomputable def ec4604_2880_1_515 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_88

@[reducible] noncomputable def ec4604_2880_1_516 :
    Nat :=
  ec4604_2880_1_20 ec4604_2880_1_494

@[reducible] noncomputable def ec4604_2880_1_517 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_263

@[reducible] noncomputable def ec4604_2880_1_518 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_141

@[reducible] noncomputable def ec4604_2880_1_519 :
    Nat :=
  Nat.mul (nat_lit 595) ec4604_2880_1_513

@[reducible] noncomputable def ec4604_2880_1_520 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_263

@[reducible] noncomputable def ec4604_2880_1_521 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_2880_1_515

@[reducible] noncomputable def ec4604_2880_1_523 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_141

@[reducible] noncomputable def ec4604_2880_1_525 :
    Nat :=
  Nat.mul (nat_lit 1) ec4604_2880_1_513

@[reducible] noncomputable def ec4604_2880_1_530 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_273

@[reducible] noncomputable def ec4604_2880_1_531 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_202

@[reducible] noncomputable def ec4604_2880_1_532 :
    Nat :=
  Nat.mul (nat_lit 400) ec4604_2880_1_518

@[reducible] noncomputable def ec4604_2880_1_533 :
    Nat :=
  Nat.add ec4604_2880_1_284 ec4604_2880_1_392

@[reducible] noncomputable def ec4604_2880_1_534 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2880_1_518

@[reducible] noncomputable def ec4604_2880_1_536 :
    Nat :=
  Nat.mul (nat_lit 1000) ec4604_2880_1_523

@[reducible] noncomputable def ec4604_2880_1_537 :
    Nat :=
  Nat.add ec4604_2880_1_402 ec4604_2880_1_270

@[reducible] noncomputable def ec4604_2880_1_538 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_273

@[reducible] noncomputable def ec4604_2880_1_540 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_202

@[reducible] noncomputable def ec4604_2880_1_545 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_223

@[reducible] noncomputable def ec4604_2880_1_546 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_289

@[reducible] noncomputable def ec4604_2880_1_548 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_223

@[reducible] noncomputable def ec4604_2880_1_549 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2880_1_538

@[reducible] noncomputable def ec4604_2880_1_550 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_289

@[reducible] noncomputable def ec4604_2880_1_553 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_257

theorem ec4604_2880_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec4604_2880_1_295 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2880_1_295 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2880_1_183 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec4604_2880_1_110 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))

@[reducible] noncomputable def ec4604_2880_1_555 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_257

@[reducible] noncomputable def ec4604_2880_1_557 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_296

@[reducible] noncomputable def ec4604_2880_1_558 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_296

@[reducible] noncomputable def ec4604_2880_1_559 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2880_1_546

@[reducible] noncomputable def ec4604_2880_1_560 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2880_1_557

@[reducible] noncomputable def ec4604_2880_1_562 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_326

@[reducible] noncomputable def ec4604_2880_1_563 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_276

@[reducible] noncomputable def ec4604_2880_1_564 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_276

@[reducible] noncomputable def ec4604_2880_1_566 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_326

theorem ec4604_2880_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) ec4604_2880_1_89 (ec4604_2880_1_526 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)

theorem ec4604_2880_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)

theorem ec4604_2880_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)

theorem ec4604_2880_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) ec4604_2880_1_95 (ec4604_2880_1_527 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)

@[reducible] noncomputable def ec4604_2880_1_574 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_343

theorem ec4604_2880_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_89 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)

@[reducible] noncomputable def ec4604_2880_1_576 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_290

@[reducible] noncomputable def ec4604_2880_1_578 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_290

@[reducible] noncomputable def ec4604_2880_1_579 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_343

theorem ec4604_2880_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_95 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)

theorem ec4604_2880_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_89 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)

theorem ec4604_2880_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec4604_2880_1_359 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2880_1_359 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2880_1_287 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))

theorem ec4604_2880_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_95 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)

theorem ec4604_2880_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_91 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P)

theorem ec4604_2880_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) ec4604_2880_1_91 (ec4604_2880_1_535 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P)

theorem ec4604_2880_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_91 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P)

theorem ec4604_2880_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_485 P) ec4604_2880_1_74 ec4604_2880_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_485 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4604_2880_1_74) (Nat.mul n ec4604_2880_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_485 P) ec4604_2880_1_74 ec4604_2880_1_139

theorem ec4604_2880_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_567 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_567 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_567 P)

theorem ec4604_2880_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P)

theorem ec4604_2880_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_567 P)

@[reducible] noncomputable def ec4604_2880_1_593 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_350

@[reducible] noncomputable def ec4604_2880_1_594 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_307

@[reducible] noncomputable def ec4604_2880_1_595 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_350

@[reducible] noncomputable def ec4604_2880_1_597 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_307

@[reducible] noncomputable def ec4604_2880_1_598 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_363

@[reducible] noncomputable def ec4604_2880_1_599 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_325

@[reducible] noncomputable def ec4604_2880_1_600 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_363

@[reducible] noncomputable def ec4604_2880_1_601 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_325

@[reducible] noncomputable def ec4604_2880_1_605 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_340

theorem ec4604_2880_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_2880_1_240 P) (ec4604_2880_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_317 P ec4604_2880_1_126 (ec4604_2880_1_240 P) (ec4604_2880_1_319 P)

@[reducible] noncomputable def ec4604_2880_1_608 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_377

@[reducible] noncomputable def ec4604_2880_1_610 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_377

@[reducible] noncomputable def ec4604_2880_1_613 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_340

@[reducible] noncomputable def ec4604_2880_1_614 :
    Nat :=
  ec4604_2880_1_405 ec4604_2880_1_385

@[reducible] noncomputable def ec4604_2880_1_616 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_352

@[reducible] noncomputable def ec4604_2880_1_617 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_352

@[reducible] noncomputable def ec4604_2880_1_619 :
    Nat :=
  ec4604_2880_1_406 ec4604_2880_1_385

@[reducible] noncomputable def ec4604_2880_1_620 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_367

@[reducible] noncomputable def ec4604_2880_1_621 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_367

@[reducible] noncomputable def ec4604_2880_1_622 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_378

@[reducible] noncomputable def ec4604_2880_1_623 :
    Nat :=
  Nat.add ec4604_2880_1_342 ec4604_2880_1_503

@[reducible] noncomputable def ec4604_2880_1_624 :
    Nat :=
  Nat.mul (nat_lit 256) ec4604_2880_1_621

@[reducible] noncomputable def ec4604_2880_1_625 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_378

@[reducible] noncomputable def ec4604_2880_1_626 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_384

@[reducible] noncomputable def ec4604_2880_1_627 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_384

@[reducible] noncomputable def ec4604_2880_1_628 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_395

@[reducible] noncomputable def ec4604_2880_1_629 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_395

theorem ec4604_2880_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_151 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)

theorem ec4604_2880_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_151 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)

theorem ec4604_2880_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) ec4604_2880_1_151 (ec4604_2880_1_611 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)

theorem ec4604_2880_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)

@[reducible] noncomputable def ec4604_2880_1_636 :
    Nat :=
  Nat.add ec4604_2880_1_410 ec4604_2880_1_441

theorem ec4604_2880_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_630 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_630 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_630 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_630 P)

@[reducible] noncomputable def ec4604_2880_1_639 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_408

@[reducible] noncomputable def ec4604_2880_1_640 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_408

@[reducible] noncomputable def ec4604_2880_1_641 :
    Nat :=
  ec4604_2880_1_443 ec4604_2880_1_429

@[reducible] noncomputable def ec4604_2880_1_642 :
    Nat :=
  ec4604_2880_1_446 ec4604_2880_1_429

@[reducible] noncomputable def ec4604_2880_1_643 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_636

@[reducible] noncomputable def ec4604_2880_1_647 :
    Nat :=
  Nat.add ec4604_2880_1_454 ec4604_2880_1_433

@[reducible] noncomputable def ec4604_2880_1_650 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_647

theorem ec4604_2880_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P)

@[reducible] noncomputable def ec4604_2880_1_653 :
    Nat :=
  Nat.add ec4604_2880_1_400 ec4604_2880_1_516

theorem ec4604_2880_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) ec4604_2880_1_99 (ec4604_2880_1_634 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P)

theorem ec4604_2880_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_99 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P)

theorem ec4604_2880_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_99 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P)

theorem ec4604_2880_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_656 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_656 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_656 P)

theorem ec4604_2880_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_656 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_656 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_656 P)

@[reducible] noncomputable def ec4604_2880_1_660 :
    Nat :=
  Nat.add ec4604_2880_1_495 ec4604_2880_1_440

@[reducible] noncomputable def ec4604_2880_1_663 :
    Nat :=
  Nat.add ec4604_2880_1_506 ec4604_2880_1_450

@[reducible] noncomputable def ec4604_2880_1_665 :
    Nat :=
  Nat.add ec4604_2880_1_426 ec4604_2880_1_520

@[reducible] noncomputable def ec4604_2880_1_667 :
    Nat :=
  Nat.add ec4604_2880_1_517 ec4604_2880_1_427

@[reducible] noncomputable def ec4604_2880_1_670 :
    Nat :=
  Nat.add ec4604_2880_1_530 ec4604_2880_1_427

@[reducible] noncomputable def ec4604_2880_1_671 :
    Nat :=
  Nat.add ec4604_2880_1_496 ec4604_2880_1_472

@[reducible] noncomputable def ec4604_2880_1_673 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_663

@[reducible] noncomputable def ec4604_2880_1_674 :
    Nat :=
  Nat.add ec4604_2880_1_453 ec4604_2880_1_518

theorem ec4604_2880_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) ec4604_2880_1_160 (ec4604_2880_1_649 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)

theorem ec4604_2880_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)

theorem ec4604_2880_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)

theorem ec4604_2880_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)

theorem ec4604_2880_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_676 P)

@[reducible] noncomputable def ec4604_2880_1_681 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_671

theorem ec4604_2880_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_676 P)

theorem ec4604_2880_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_676 P)

theorem ec4604_2880_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_676 P)

theorem ec4604_2880_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_676 P)

@[reducible] noncomputable def ec4604_2880_1_689 :
    Nat :=
  Nat.add ec4604_2880_1_492 ec4604_2880_1_514

@[reducible] noncomputable def ec4604_2880_1_690 :
    Nat :=
  Nat.add ec4604_2880_1_562 ec4604_2880_1_414

@[reducible] noncomputable def ec4604_2880_1_691 :
    Nat :=
  Nat.add ec4604_2880_1_521 ec4604_2880_1_474

@[reducible] noncomputable def ec4604_2880_1_694 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15103999)) ec4604_2880_1_674

@[reducible] noncomputable def ec4604_2880_1_696 :
    Nat :=
  Nat.add ec4604_2880_1_510 ec4604_2880_1_514

@[reducible] noncomputable def ec4604_2880_1_697 :
    Nat :=
  ec4604_2880_1_8 ec4604_2880_1_689

@[reducible] noncomputable def ec4604_2880_1_699 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1106)) ec4604_2880_1_691

@[reducible] noncomputable def ec4604_2880_1_700 :
    Nat :=
  Nat.add ec4604_2880_1_478 ec4604_2880_1_545

@[reducible] noncomputable def ec4604_2880_1_701 :
    Nat :=
  Nat.add ec4604_2880_1_420 ec4604_2880_1_579

@[reducible] noncomputable def ec4604_2880_1_703 :
    Nat :=
  Nat.add ec4604_2880_1_534 ec4604_2880_1_501

@[reducible] noncomputable def ec4604_2880_1_705 :
    Nat :=
  ec4604_2880_1_23 ec4604_2880_1_696

@[reducible] noncomputable def ec4604_2880_1_706 :
    Nat :=
  Nat.add ec4604_2880_1_593 ec4604_2880_1_427

theorem ec4604_2880_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 426120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 426120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)

@[reducible] noncomputable def ec4604_2880_1_709 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_701

@[reducible] noncomputable def ec4604_2880_1_710 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_703

theorem ec4604_2880_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 426120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 426120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_161 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)

theorem ec4604_2880_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 426120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 426120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_161 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)

theorem ec4604_2880_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) ec4604_2880_1_161 (ec4604_2880_1_668 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)

theorem ec4604_2880_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_711 P)

theorem ec4604_2880_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_711 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_711 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_711 P)

theorem ec4604_2880_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_711 P)

@[reducible] noncomputable def ec4604_2880_1_720 :
    Nat :=
  Nat.add ec4604_2880_1_508 ec4604_2880_1_550

theorem ec4604_2880_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_711 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_711 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_711 P)

theorem ec4604_2880_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_711 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_711 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_711 P)

@[reducible] noncomputable def ec4604_2880_1_723 :
    Nat :=
  ec4604_2880_1_21 ec4604_2880_1_720

theorem ec4604_2880_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) ec4604_2880_1_74 ec4604_2880_1_229 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_676 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4604_2880_1_74) (Nat.mul n ec4604_2880_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_680 P ec4604_2880_1_74 ec4604_2880_1_229

@[reducible] noncomputable def ec4604_2880_1_729 :
    Nat :=
  Nat.add ec4604_2880_1_536 ec4604_2880_1_594

@[reducible] noncomputable def ec4604_2880_1_731 :
    Nat :=
  Nat.add ec4604_2880_1_601 ec4604_2880_1_525

@[reducible] noncomputable def ec4604_2880_1_732 :
    Nat :=
  Nat.add ec4604_2880_1_599 ec4604_2880_1_540

@[reducible] noncomputable def ec4604_2880_1_733 :
    Nat :=
  Nat.add ec4604_2880_1_576 ec4604_2880_1_553

@[reducible] noncomputable def ec4604_2880_1_734 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_729

@[reducible] noncomputable def ec4604_2880_1_735 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_732

@[reducible] noncomputable def ec4604_2880_1_736 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_733

theorem ec4604_2880_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P) ec4604_2880_1_18 ec4604_2880_1_195 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P) ec4604_2880_1_18 (ec4604_2880_1_297 P) ec4604_2880_1_195 (ec4604_2880_1_456 P)

theorem ec4604_2880_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412 ec4604_2880_1_31 ec4604_2880_1_182 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412 ec4604_2880_1_31 ec4604_2880_1_302 ec4604_2880_1_182 ec4604_2880_1_460

@[reducible] noncomputable def ec4604_2880_1_740 :
    Nat :=
  Nat.add ec4604_2880_1_597 ec4604_2880_1_578

@[reducible] noncomputable def ec4604_2880_1_741 :
    Nat :=
  Nat.add ec4604_2880_1_624 ec4604_2880_1_519

theorem ec4604_2880_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P) ec4604_2880_1_1 ec4604_2880_1_199 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P) ec4604_2880_1_1 (ec4604_2880_1_313 P) ec4604_2880_1_199 (ec4604_2880_1_476 P)

theorem ec4604_2880_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) ec4604_2880_1_61 (ec4604_2880_1_311 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_487 P ec4604_2880_1_61 (ec4604_2880_1_112 P) (ec4604_2880_1_311 P) (ec4604_2880_1_486 P)

@[reducible] noncomputable def ec4604_2880_1_744 :
    Nat :=
  Nat.add ec4604_2880_1_605 ec4604_2880_1_564

@[reducible] noncomputable def ec4604_2880_1_745 :
    Nat :=
  Nat.add ec4604_2880_1_619 ec4604_2880_1_558

@[reducible] noncomputable def ec4604_2880_1_747 :
    Nat :=
  Nat.add ec4604_2880_1_548 ec4604_2880_1_620

@[reducible] noncomputable def ec4604_2880_1_748 :
    Nat :=
  ec4604_2880_1_14 ec4604_2880_1_741

@[reducible] noncomputable def ec4604_2880_1_749 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_740

theorem ec4604_2880_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec4604_2880_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_337 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_320 P (ec4604_2880_1_41 P) (ec4604_2880_1_108 P) (ec4604_2880_1_606 P))).1

@[reducible] noncomputable def ec4604_2880_1_752 :
    Nat :=
  Nat.add ec4604_2880_1_574 ec4604_2880_1_608

@[reducible] noncomputable def ec4604_2880_1_753 :
    Nat :=
  Nat.add ec4604_2880_1_531 ec4604_2880_1_627

@[reducible] noncomputable def ec4604_2880_1_754 :
    Nat :=
  Nat.add ec4604_2880_1_595 ec4604_2880_1_598

@[reducible] noncomputable def ec4604_2880_1_755 :
    Nat :=
  Nat.add ec4604_2880_1_628 ec4604_2880_1_525

@[reducible] noncomputable def ec4604_2880_1_757 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_744

@[reducible] noncomputable def ec4604_2880_1_759 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_745

@[reducible] noncomputable def ec4604_2880_1_761 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_752

@[reducible] noncomputable def ec4604_2880_1_762 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_753

@[reducible] noncomputable def ec4604_2880_1_764 :
    Nat :=
  ec4604_2880_1_3 ec4604_2880_1_754

theorem ec4604_2880_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_2880_1_77 P)) (ec4604_2880_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_337 P (ec4604_2880_1_77 P) (ec4604_2880_1_317 P (ec4604_2880_1_41 P) (ec4604_2880_1_108 P) (ec4604_2880_1_606 P))).1

@[reducible] noncomputable def ec4604_2880_1_766 :
    Nat :=
  Nat.add ec4604_2880_1_532 ec4604_2880_1_639

@[reducible] noncomputable def ec4604_2880_1_767 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_766

@[reducible] noncomputable def ec4604_2880_1_768 :
    Nat :=
  Nat.add ec4604_2880_1_697 ec4604_2880_1_447

@[reducible] noncomputable def ec4604_2880_1_769 :
    Nat :=
  Nat.add ec4604_2880_1_617 ec4604_2880_1_622

@[reducible] noncomputable def ec4604_2880_1_771 :
    Nat :=
  Nat.add ec4604_2880_1_549 ec4604_2880_1_667

@[reducible] noncomputable def ec4604_2880_1_773 :
    Nat :=
  Nat.add ec4604_2880_1_694 ec4604_2880_1_507

@[reducible] noncomputable def ec4604_2880_1_775 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_771

@[reducible] noncomputable def ec4604_2880_1_777 :
    Nat :=
  Nat.add ec4604_2880_1_559 ec4604_2880_1_670

@[reducible] noncomputable def ec4604_2880_1_780 :
    Nat :=
  Nat.add ec4604_2880_1_626 ec4604_2880_1_629

@[reducible] noncomputable def ec4604_2880_1_781 :
    Nat :=
  Nat.add ec4604_2880_1_640 ec4604_2880_1_625

@[reducible] noncomputable def ec4604_2880_1_782 :
    Nat :=
  ec4604_2880_1_7 ec4604_2880_1_777

@[reducible] noncomputable def ec4604_2880_1_785 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_781

@[reducible] noncomputable def ec4604_2880_1_786 :
    Nat :=
  Nat.add ec4604_2880_1_610 ec4604_2880_1_660

@[reducible] noncomputable def ec4604_2880_1_788 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_786

@[reducible] noncomputable def ec4604_2880_1_791 :
    Nat :=
  Nat.add ec4604_2880_1_665 ec4604_2880_1_614

@[reducible] noncomputable def ec4604_2880_1_792 :
    Nat :=
  Nat.add ec4604_2880_1_560 ec4604_2880_1_706

@[reducible] noncomputable def ec4604_2880_1_794 :
    Nat :=
  Nat.add ec4604_2880_1_600 ec4604_2880_1_690

@[reducible] noncomputable def ec4604_2880_1_796 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_791

@[reducible] noncomputable def ec4604_2880_1_798 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec4604_2880_1_794

@[reducible] noncomputable def ec4604_2880_1_801 :
    Nat :=
  ec4604_2880_1_3 ec4604_2880_1_792

theorem ec4604_2880_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)) (ec4604_2880_1_297 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_89 ec4604_2880_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_575 P ec4604_2880_1_44 (ec4604_2880_1_297 P) (ec4604_2880_1_331 P) (ec4604_2880_1_569 P)

theorem ec4604_2880_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) ec4604_2880_1_53 ec4604_2880_1_329 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_572 P ec4604_2880_1_53 (ec4604_2880_1_297 P) ec4604_2880_1_329 (ec4604_2880_1_573 P)

theorem ec4604_2880_1_804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) ec4604_2880_1_44 (ec4604_2880_1_331 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_571 P ec4604_2880_1_44 (ec4604_2880_1_297 P) (ec4604_2880_1_331 P) (ec4604_2880_1_569 P)

theorem ec4604_2880_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) ec4604_2880_1_59 (ec4604_2880_1_283 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_589 P ec4604_2880_1_59 (ec4604_2880_1_359 P) (ec4604_2880_1_283 P) (ec4604_2880_1_585 P)

@[reducible] noncomputable def ec4604_2880_1_806 :
    Nat :=
  Nat.add ec4604_2880_1_555 ec4604_2880_1_731

@[reducible] noncomputable def ec4604_2880_1_807 :
    Nat :=
  Nat.add ec4604_2880_1_643 ec4604_2880_1_673

@[reducible] noncomputable def ec4604_2880_1_809 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_806

@[reducible] noncomputable def ec4604_2880_1_810 :
    Nat :=
  Nat.add ec4604_2880_1_700 ec4604_2880_1_642

@[reducible] noncomputable def ec4604_2880_1_811 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_810

@[reducible] noncomputable def ec4604_2880_1_812 :
    Nat :=
  Nat.add ec4604_2880_1_563 ec4604_2880_1_747

@[reducible] noncomputable def ec4604_2880_1_813 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_812

theorem ec4604_2880_1_814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) ec4604_2880_1_10 ec4604_2880_1_192 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_487 P ec4604_2880_1_10 (ec4604_2880_1_77 P) ec4604_2880_1_192 (ec4604_2880_1_743 P)

@[reducible] noncomputable def ec4604_2880_1_815 :
    Nat :=
  Nat.add ec4604_2880_1_681 ec4604_2880_1_710

@[reducible] noncomputable def ec4604_2880_1_816 :
    Nat :=
  Nat.add ec4604_2880_1_769 ec4604_2880_1_613

@[reducible] noncomputable def ec4604_2880_1_817 :
    Nat :=
  Nat.add ec4604_2880_1_641 ec4604_2880_1_755

@[reducible] noncomputable def ec4604_2880_1_818 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_816

@[reducible] noncomputable def ec4604_2880_1_819 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_817

theorem ec4604_2880_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) ec4604_2880_1_82 (ec4604_2880_1_413 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_635 P ec4604_2880_1_82 (ec4604_2880_1_297 P) (ec4604_2880_1_413 P) (ec4604_2880_1_633 P)

@[reducible] noncomputable def ec4604_2880_1_821 :
    Nat :=
  Nat.add ec4604_2880_1_780 ec4604_2880_1_616

@[reducible] noncomputable def ec4604_2880_1_822 :
    Nat :=
  ec4604_2880_1_34 ec4604_2880_1_821

@[reducible] noncomputable def ec4604_2880_1_824 :
    Nat :=
  Nat.add ec4604_2880_1_761 ec4604_2880_1_709

@[reducible] noncomputable def ec4604_2880_1_827 :
    Nat :=
  Nat.add ec4604_2880_1_788 ec4604_2880_1_650

theorem ec4604_2880_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_97 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_488 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 262406148)) (ec4604_2880_1_814 P)

@[reducible] noncomputable def ec4604_2880_1_829 :
    Nat :=
  Nat.add ec4604_2880_1_749 ec4604_2880_1_734

theorem ec4604_2880_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) ec4604_2880_1_42 (ec4604_2880_1_422 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_652 P ec4604_2880_1_42 (ec4604_2880_1_381 P) (ec4604_2880_1_422 P) (ec4604_2880_1_654 P)

@[reducible] noncomputable def ec4604_2880_1_831 :
    Nat :=
  Nat.add ec4604_2880_1_748 ec4604_2880_1_736

theorem ec4604_2880_1_832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) ec4604_2880_1_2 ec4604_2880_1_205 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_589 P ec4604_2880_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_205 (ec4604_2880_1_805 P)

theorem ec4604_2880_1_833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) ec4604_2880_1_16 ec4604_2880_1_227 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_571 P ec4604_2880_1_16 (ec4604_2880_1_77 P) ec4604_2880_1_227 (ec4604_2880_1_804 P)

theorem ec4604_2880_1_834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) ec4604_2880_1_6 ec4604_2880_1_180 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_572 P ec4604_2880_1_6 ec4604_2880_1_113 ec4604_2880_1_180 (ec4604_2880_1_803 P)

@[reducible] noncomputable def ec4604_2880_1_836 :
    Nat :=
  Nat.add ec4604_2880_1_764 ec4604_2880_1_759

@[reducible] noncomputable def ec4604_2880_1_838 :
    Nat :=
  Nat.add ec4604_2880_1_705 ec4604_2880_1_801

theorem ec4604_2880_1_839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) ec4604_2880_1_84 (ec4604_2880_1_607 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_678 P ec4604_2880_1_84 (ec4604_2880_1_112 P) (ec4604_2880_1_607 P) (ec4604_2880_1_675 P)

@[reducible] noncomputable def ec4604_2880_1_840 :
    Nat :=
  Nat.add ec4604_2880_1_723 ec4604_2880_1_798

@[reducible] noncomputable def ec4604_2880_1_842 :
    Nat :=
  Nat.add ec4604_2880_1_785 ec4604_2880_1_762

theorem ec4604_2880_1_843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) ec4604_2880_1_81 ec4604_2880_1_528 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_708 P ec4604_2880_1_81 (ec4604_2880_1_381 P) ec4604_2880_1_528 (ec4604_2880_1_714 P)

@[reducible] noncomputable def ec4604_2880_1_845 :
    Nat :=
  Nat.add ec4604_2880_1_775 ec4604_2880_1_782

@[reducible] noncomputable def ec4604_2880_1_846 :
    Nat :=
  Nat.add ec4604_2880_1_809 ec4604_2880_1_757

@[reducible] noncomputable def ec4604_2880_1_847 :
    Nat :=
  Nat.add ec4604_2880_1_813 ec4604_2880_1_735

theorem ec4604_2880_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_95 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_583 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949700)) (ec4604_2880_1_834 P)

theorem ec4604_2880_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) ec4604_2880_1_55 ec4604_2880_1_333 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_635 P ec4604_2880_1_55 (ec4604_2880_1_77 P) ec4604_2880_1_333 (ec4604_2880_1_820 P)

@[reducible] noncomputable def ec4604_2880_1_850 :
    Nat :=
  Nat.add ec4604_2880_1_767 ec4604_2880_1_815

@[reducible] noncomputable def ec4604_2880_1_851 :
    Nat :=
  Nat.add ec4604_2880_1_699 ec4604_2880_1_829

theorem ec4604_2880_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) ec4604_2880_1_28 ec4604_2880_1_198 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_652 P ec4604_2880_1_28 (ec4604_2880_1_322 P) ec4604_2880_1_198 (ec4604_2880_1_830 P)

@[reducible] noncomputable def ec4604_2880_1_853 :
    Nat :=
  Nat.add ec4604_2880_1_796 ec4604_2880_1_824

@[reducible] noncomputable def ec4604_2880_1_856 :
    Nat :=
  Nat.add ec4604_2880_1_768 ec4604_2880_1_840

@[reducible] noncomputable def ec4604_2880_1_857 :
    Nat :=
  Nat.add ec4604_2880_1_827 ec4604_2880_1_807

theorem ec4604_2880_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) ec4604_2880_1_49 (ec4604_2880_1_431 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_678 P ec4604_2880_1_49 ec4604_2880_1_302 (ec4604_2880_1_431 P) (ec4604_2880_1_839 P)

theorem ec4604_2880_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) ec4604_2880_1_29 ec4604_2880_1_217 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_635 P ec4604_2880_1_29 ec4604_2880_1_113 ec4604_2880_1_217 (ec4604_2880_1_849 P)

@[reducible] noncomputable def ec4604_2880_1_861 :
    Nat :=
  Nat.add ec4604_2880_1_822 ec4604_2880_1_818

theorem ec4604_2880_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) ec4604_2880_1_46 ec4604_2880_1_332 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_708 P ec4604_2880_1_46 ec4604_2880_1_302 ec4604_2880_1_332 (ec4604_2880_1_843 P)

@[reducible] noncomputable def ec4604_2880_1_863 :
    Nat :=
  Nat.add ec4604_2880_1_773 ec4604_2880_1_851

@[reducible] noncomputable def ec4604_2880_1_864 :
    Nat :=
  Nat.add ec4604_2880_1_811 ec4604_2880_1_847

theorem ec4604_2880_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_151 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_631 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949708)) (ec4604_2880_1_860 P)

theorem ec4604_2880_1_866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) ec4604_2880_1_5 (ec4604_2880_1_356 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_678 P ec4604_2880_1_5 ec4604_2880_1_74 (ec4604_2880_1_356 P) (ec4604_2880_1_859 P)

theorem ec4604_2880_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_160 ec4604_2880_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_679 P ec4604_2880_1_5 ec4604_2880_1_74 (ec4604_2880_1_356 P) (ec4604_2880_1_859 P)

@[reducible] noncomputable def ec4604_2880_1_868 :
    Nat :=
  Nat.add ec4604_2880_1_838 ec4604_2880_1_845

theorem ec4604_2880_1_870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) ec4604_2880_1_33 ec4604_2880_1_207 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_708 P ec4604_2880_1_33 ec4604_2880_1_106 ec4604_2880_1_207 (ec4604_2880_1_862 P)

@[reducible] noncomputable def ec4604_2880_1_871 :
    Nat :=
  Nat.add ec4604_2880_1_842 ec4604_2880_1_850

@[reducible] noncomputable def ec4604_2880_1_872 :
    Nat :=
  Nat.add ec4604_2880_1_819 ec4604_2880_1_861

@[reducible] noncomputable def ec4604_2880_1_874 :
    Nat :=
  Nat.add ec4604_2880_1_836 ec4604_2880_1_853

theorem ec4604_2880_1_875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_161 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_712 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 426120)) (ec4604_2880_1_870 P)

@[reducible] noncomputable def ec4604_2880_1_876 :
    Nat :=
  Nat.add ec4604_2880_1_831 ec4604_2880_1_864

theorem ec4604_2880_1_877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_2880_1_362 P) (ec4604_2880_1_77 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec4604_2880_1_362 P) (ec4604_2880_1_77 P)) (@LE.le.{0} Real Real.instLE (Real.exp (ec4604_2880_1_349 (ec4604_2880_1_269 P))) (ec4604_2880_1_77 P)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec4604_2880_1_362 P) (ec4604_2880_1_77 P)) (@LE.le.{0} Real Real.instLE (Real.exp (ec4604_2880_1_349 (ec4604_2880_1_269 P))) (ec4604_2880_1_77 P))) (@ec4604_2880_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_269 P) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (Real.exp (ec4604_2880_1_349 _a)) (ec4604_2880_1_77 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X.eq_1 P))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (Real.exp (ec4604_2880_1_349 (ec4604_2880_1_269 P))) (ec4604_2880_1_77 P)) (@LE.le.{0} Real Real.instLE (ec4604_2880_1_502 P) (ec4604_2880_1_77 P)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (Real.exp (ec4604_2880_1_349 (ec4604_2880_1_269 P))) (ec4604_2880_1_77 P)) (@LE.le.{0} Real Real.instLE (ec4604_2880_1_502 P) (ec4604_2880_1_77 P))) (@ec4604_2880_1_0 (ec4604_2880_1_489 P) (ec4604_2880_1_490 P) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (Real.exp _a) (ec4604_2880_1_77 P)) (@Eq.symm.{1} Real (ec4604_2880_1_490 P) (ec4604_2880_1_489 P) (@mul_assoc.{0} Real Real.instSemigroup ec4604_2880_1_287 (ec4604_2880_1_68 P) (ec4604_2880_1_9 P))))) (@Nat.le_ceil.{0} Real Real.semiring Real.linearOrder ec4604_2880_1_47 (ec4604_2880_1_502 P)))

theorem ec4604_2880_1_878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_362 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_77 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec4604_2880_1_362 P) (ec4604_2880_1_77 P) (ec4604_2880_1_877 P) (ec4604_2880_1_371 P)

@[reducible] noncomputable def ec4604_2880_1_879 :
    Nat :=
  Nat.add ec4604_2880_1_856 ec4604_2880_1_857

@[reducible] noncomputable def ec4604_2880_1_881 :
    Nat :=
  Nat.add ec4604_2880_1_846 ec4604_2880_1_872

theorem ec4604_2880_1_882 :
    @LT.lt.{0} Real Real.instLT ec4604_2880_1_314 ec4604_2880_1_118 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412 (Nat.add ec4604_2880_1_196 ec4604_2880_1_154) ec4604_2880_1_314 ec4604_2880_1_118 (Nat.mul (nat_lit 10) ec4604_2880_1_168) (Nat.mul (nat_lit 7) ec4604_2880_1_102) (ec4604_2880_1_481 ec4604_2880_1_302 ec4604_2880_1_168 (nat_lit 10) (ec4604_2880_1_457 ec4604_2880_1_31 ec4604_2880_1_302 ec4604_2880_1_182 ec4604_2880_1_460)) (ec4604_2880_1_477 ec4604_2880_1_74 ec4604_2880_1_102 (nat_lit 7) (ec4604_2880_1_465 (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4604_2880_1_738)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4604_2880_1_461 ec4604_2880_1_316 ec4604_2880_1_119 ec4604_2880_1_196 ec4604_2880_1_154 (ec4604_2880_1_477 ec4604_2880_1_302 ec4604_2880_1_131 (nat_lit 100) (ec4604_2880_1_465 ec4604_2880_1_31 ec4604_2880_1_302 ec4604_2880_1_182 ec4604_2880_1_460)) (ec4604_2880_1_481 ec4604_2880_1_74 ec4604_2880_1_86 (nat_lit 70) (ec4604_2880_1_457 (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4604_2880_1_738)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

@[reducible] noncomputable def ec4604_2880_1_883 :
    Nat :=
  Nat.add ec4604_2880_1_863 ec4604_2880_1_871

@[reducible] noncomputable def ec4604_2880_1_885 :
    Nat :=
  Nat.add ec4604_2880_1_868 ec4604_2880_1_874

theorem ec4604_2880_1_886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P) (Nat.add ec4604_2880_1_220 ec4604_2880_1_288) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_313 P) (nat_lit 0) (ec4604_2880_1_71 ec4604_2880_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2880_1_475 P)) (ec4604_2880_1_483 P ec4604_2880_1_1 (ec4604_2880_1_313 P) ec4604_2880_1_199 (ec4604_2880_1_476 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_475 P) ec4604_2880_1_220 ec4604_2880_1_288 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_475 P) ec4604_2880_1_145 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_475 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_475 P)) (ec4604_2880_1_470 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_2880_1_742 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_475 P) ec4604_2880_1_116 (ec4604_2880_1_313 P) ec4604_2880_1_136 ec4604_2880_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_475 P) ec4604_2880_1_74 ec4604_2880_1_83 (nat_lit 1048576) (ec4604_2880_1_483 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_2880_1_742 P))) (ec4604_2880_1_470 P ec4604_2880_1_1 (ec4604_2880_1_313 P) ec4604_2880_1_199 (ec4604_2880_1_476 P)) (ec4604_2880_1_337 P ec4604_2880_1_74 (ec4604_2880_1_320 P ec4604_2880_1_126 (ec4604_2880_1_240 P) (ec4604_2880_1_319 P))).1)))

@[reducible] noncomputable def ec4604_2880_1_887 :
    Nat :=
  Nat.add ec4604_2880_1_876 ec4604_2880_1_881

theorem ec4604_2880_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec4604_2880_1_120 (ec4604_2880_1_112 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_157 (ec4604_2880_1_374 P) (ec4604_2880_1_112 P) (ec4604_2880_1_157 (ec4604_2880_1_359 P) (ec4604_2880_1_374 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P) (Nat.add ec4604_2880_1_330 ec4604_2880_1_351) ec4604_2880_1_120 (ec4604_2880_1_359 P) (Nat.mul (nat_lit 1000) ec4604_2880_1_143) (ec4604_2880_1_109 ec4604_2880_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_590 P) ec4604_2880_1_74 ec4604_2880_1_143 (nat_lit 1000) (ec4604_2880_1_584 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8004)) (ec4604_2880_1_832 P))) (ec4604_2880_1_586 P ec4604_2880_1_59 (ec4604_2880_1_359 P) (ec4604_2880_1_283 P) (ec4604_2880_1_585 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_590 P) ec4604_2880_1_330 ec4604_2880_1_351 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_590 P) ec4604_2880_1_298 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_590 P) ec4604_2880_1_74 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_144 ec4604_2880_1_188 (ec4604_2880_1_586 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8004)) (ec4604_2880_1_832 P)) (ec4604_2880_1_584 P ec4604_2880_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_205 (ec4604_2880_1_805 P)) (ec4604_2880_1_17 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2880_1_590 P) (ec4604_2880_1_35 P) (ec4604_2880_1_359 P) ec4604_2880_1_246 ec4604_2880_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_590 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_186 (nat_lit 1000) (ec4604_2880_1_586 P ec4604_2880_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_205 (ec4604_2880_1_805 P))) (ec4604_2880_1_584 P ec4604_2880_1_59 (ec4604_2880_1_359 P) (ec4604_2880_1_283 P) (ec4604_2880_1_585 P)) (ec4604_2880_1_582 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec4604_2880_1_374 P) (ec4604_2880_1_359 P) (ec4604_2880_1_370 P))) (ec4604_2880_1_878 P)

theorem ec4604_2880_1_889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec4604_2880_1_107 (ec4604_2880_1_297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P) (Nat.add ec4604_2880_1_369 ec4604_2880_1_623) ec4604_2880_1_107 (ec4604_2880_1_297 P) (Nat.mul (nat_lit 64487423) ec4604_2880_1_213) (ec4604_2880_1_176 ec4604_2880_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_630 P) ec4604_2880_1_74 ec4604_2880_1_213 (nat_lit 64487423) (ec4604_2880_1_865 P)) (ec4604_2880_1_632 P ec4604_2880_1_82 (ec4604_2880_1_297 P) (ec4604_2880_1_413 P) (ec4604_2880_1_633 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_637 P ec4604_2880_1_369 ec4604_2880_1_623 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_630 P) ec4604_2880_1_114 (ec4604_2880_1_77 P) ec4604_2880_1_225 ec4604_2880_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_630 P) ec4604_2880_1_74 ec4604_2880_1_216 (nat_lit 64487424) (ec4604_2880_1_632 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949708)) (ec4604_2880_1_860 P))) (ec4604_2880_1_631 P ec4604_2880_1_55 (ec4604_2880_1_77 P) ec4604_2880_1_333 (ec4604_2880_1_820 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P) (Nat.add ec4604_2880_1_355 ec4604_2880_1_435) ec4604_2880_1_114 (ec4604_2880_1_77 P) (Nat.mul (nat_lit 64487424) ec4604_2880_1_139) (ec4604_2880_1_111 ec4604_2880_1_10) (ec4604_2880_1_587 P (nat_lit 64487424) (ec4604_2880_1_828 P)) (ec4604_2880_1_484 P ec4604_2880_1_10 (ec4604_2880_1_77 P) ec4604_2880_1_192 (ec4604_2880_1_743 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_485 P) ec4604_2880_1_355 ec4604_2880_1_435 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_485 P) ec4604_2880_1_347 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_485 P) ec4604_2880_1_120 (ec4604_2880_1_112 P) ec4604_2880_1_177 ec4604_2880_1_245 (ec4604_2880_1_493 P ec4604_2880_1_74 ec4604_2880_1_148 (nat_lit 1000) (ec4604_2880_1_484 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 262406148)) (ec4604_2880_1_814 P))) (ec4604_2880_1_488 P ec4604_2880_1_61 (ec4604_2880_1_112 P) (ec4604_2880_1_311 P) (ec4604_2880_1_486 P)) (ec4604_2880_1_888 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_485 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2880_1_112 P)) (ec4604_2880_1_101 P ec4604_2880_1_116) ec4604_2880_1_266 ec4604_2880_1_323 (ec4604_2880_1_493 P (ec4604_2880_1_112 P) ec4604_2880_1_231 (nat_lit 65536) (ec4604_2880_1_484 P ec4604_2880_1_61 (ec4604_2880_1_112 P) (ec4604_2880_1_311 P) (ec4604_2880_1_486 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_2880_1_485 P) (ec4604_2880_1_77 P) ec4604_2880_1_116 ec4604_2880_1_210 ec4604_2880_1_187 (ec4604_2880_1_488 P ec4604_2880_1_10 (ec4604_2880_1_77 P) ec4604_2880_1_192 (ec4604_2880_1_743 P)) (ec4604_2880_1_587 P (nat_lit 1048576) (ec4604_2880_1_828 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_2880_1_77 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec4604_2880_1_12 P)).1))))) (ec4604_2880_1_637 P ec4604_2880_1_342 ec4604_2880_1_503 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_630 P) ec4604_2880_1_113 ec4604_2880_1_74 ec4604_2880_1_249 ec4604_2880_1_213 (ec4604_2880_1_632 P ec4604_2880_1_29 ec4604_2880_1_113 ec4604_2880_1_217 (ec4604_2880_1_849 P)) (ec4604_2880_1_865 P) ec4604_2880_1_430) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2880_1_630 P) (ec4604_2880_1_268 P) (ec4604_2880_1_297 P) ec4604_2880_1_368 ec4604_2880_1_279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_2880_1_630 P) (ec4604_2880_1_77 P) ec4604_2880_1_134 ec4604_2880_1_253 ec4604_2880_1_232 (ec4604_2880_1_632 P ec4604_2880_1_55 (ec4604_2880_1_77 P) ec4604_2880_1_333 (ec4604_2880_1_820 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_2880_1_630 P) ec4604_2880_1_113 ec4604_2880_1_232 (ec4604_2880_1_631 P ec4604_2880_1_29 ec4604_2880_1_113 ec4604_2880_1_217 (ec4604_2880_1_849 P)))) (ec4604_2880_1_631 P ec4604_2880_1_82 (ec4604_2880_1_297 P) (ec4604_2880_1_413 P) (ec4604_2880_1_633 P)) (ec4604_2880_1_267 P))))

theorem ec4604_2880_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_464 P) (Nat.add ec4604_2880_1_140 ec4604_2880_1_132) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_480 P ec4604_2880_1_107 (ec4604_2880_1_297 P) ec4604_2880_1_140 ec4604_2880_1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_464 P) ec4604_2880_1_74 ec4604_2880_1_85 (nat_lit 64487423) (ec4604_2880_1_462 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949696)) (ec4604_2880_1_737 P))) (ec4604_2880_1_468 P ec4604_2880_1_18 (ec4604_2880_1_297 P) ec4604_2880_1_195 (ec4604_2880_1_456 P)) (ec4604_2880_1_889 P)

theorem ec4604_2880_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_464 P) ec4604_2880_1_222 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_464 P) (Nat.add ec4604_2880_1_285 ec4604_2880_1_222) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_464 P) ec4604_2880_1_285 ec4604_2880_1_222 Bool.true Bool.true (ec4604_2880_1_890 P)

theorem ec4604_2880_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) (Nat.add ec4604_2880_1_185 ec4604_2880_1_242) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_588 P ec4604_2880_1_107 (ec4604_2880_1_297 P) ec4604_2880_1_185 ec4604_2880_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_567 P) ec4604_2880_1_74 ec4604_2880_1_153 (nat_lit 64487423) (ec4604_2880_1_580 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949700)) (ec4604_2880_1_834 P))) (ec4604_2880_1_583 P ec4604_2880_1_53 (ec4604_2880_1_297 P) ec4604_2880_1_329 (ec4604_2880_1_573 P)) (ec4604_2880_1_889 P)

theorem ec4604_2880_1_893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) ec4604_2880_1_251 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) (Nat.add ec4604_2880_1_345 ec4604_2880_1_251) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_591 P ec4604_2880_1_345 ec4604_2880_1_251 Bool.true Bool.true (ec4604_2880_1_892 P)

theorem ec4604_2880_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_464 P) (Nat.add ec4604_2880_1_285 ec4604_2880_1_222) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_891 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_464 P) ec4604_2880_1_163 Bool.true (nat_lit 64487422) (ec4604_2880_1_480 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_464 P)) (ec4604_2880_1_468 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949696)) (ec4604_2880_1_737 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec4604_2880_1_895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P) (Nat.add ec4604_2880_1_285 ec4604_2880_1_222) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_297 P) (nat_lit 0) (ec4604_2880_1_73 ec4604_2880_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2880_1_464 P)) (ec4604_2880_1_462 P ec4604_2880_1_18 (ec4604_2880_1_297 P) ec4604_2880_1_195 (ec4604_2880_1_456 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_894 P)

theorem ec4604_2880_1_896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_297 P) (ec4604_2880_1_895 P)

theorem ec4604_2880_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec4604_2880_1_297 P) ec4604_2880_1_72) (ec4604_2880_1_297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_360 P).2.2.2 (ec4604_2880_1_896 P)

theorem ec4604_2880_1_898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_2880_1_297 P) (ec4604_2880_1_372 P) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_372 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_297 P) (ec4604_2880_1_372 P) (ec4604_2880_1_895 P)

theorem ec4604_2880_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_372 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_898 P (ec4604_2880_1_361 P)

theorem ec4604_2880_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_297 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_372 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec4604_2880_1_297 P) (ec4604_2880_1_372 P) (ec4604_2880_1_361 P) (ec4604_2880_1_895 P)

theorem ec4604_2880_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_372 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_297 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec4604_2880_1_372 P) (ec4604_2880_1_297 P) (ec4604_2880_1_897 P)

theorem ec4604_2880_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec4604_2880_1_372 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec4604_2880_1_74)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec4604_2880_1_372 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec4604_2880_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_52 (nat_lit 64) (ec4604_2880_1_372 P) ec4604_2880_1_74 (ec4604_2880_1_899 P)

theorem ec4604_2880_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) (Nat.add ec4604_2880_1_345 ec4604_2880_1_251) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_893 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_567 P) ec4604_2880_1_200 Bool.true (nat_lit 64487421) (ec4604_2880_1_588 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_567 P)) (ec4604_2880_1_848 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec4604_2880_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec4604_2880_1_382 (ec4604_2880_1_381 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2880_1_372 P) ec4604_2880_1_103 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2880_1_372 P) ec4604_2880_1_103) (ec4604_2880_1_381 P) ec4604_2880_1_382 (ec4604_2880_1_902 P)

theorem ec4604_2880_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_656 P) (Nat.add ec4604_2880_1_181 ec4604_2880_1_241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_656 P) (ec4604_2880_1_322 P) (ec4604_2880_1_381 P) ec4604_2880_1_181 ec4604_2880_1_241 (ec4604_2880_1_657 P ec4604_2880_1_28 (ec4604_2880_1_322 P) ec4604_2880_1_198 (ec4604_2880_1_830 P)) (ec4604_2880_1_655 P ec4604_2880_1_42 (ec4604_2880_1_381 P) (ec4604_2880_1_422 P) (ec4604_2880_1_654 P)) (ec4604_2880_1_900 P)

theorem ec4604_2880_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_656 P) (Nat.mul (Nat.succ (nat_lit 9)) ec4604_2880_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_656 P) ec4604_2880_1_346 Bool.false (nat_lit 9) (ec4604_2880_1_907 P)

theorem ec4604_2880_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_567 P) (Nat.add ec4604_2880_1_299 ec4604_2880_1_436) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_591 P ec4604_2880_1_299 ec4604_2880_1_436 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_567 P) ec4604_2880_1_113 ec4604_2880_1_74 ec4604_2880_1_208 ec4604_2880_1_149 (ec4604_2880_1_580 P ec4604_2880_1_6 ec4604_2880_1_113 ec4604_2880_1_180 (ec4604_2880_1_803 P)) (ec4604_2880_1_848 P) ec4604_2880_1_430) (ec4604_2880_1_904 P)

theorem ec4604_2880_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec4604_2880_1_113 (ec4604_2880_1_297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P) (Nat.add ec4604_2880_1_299 ec4604_2880_1_436) ec4604_2880_1_113 (ec4604_2880_1_297 P) (ec4604_2880_1_128 ec4604_2880_1_6) (ec4604_2880_1_115 ec4604_2880_1_53) (ec4604_2880_1_583 P ec4604_2880_1_6 ec4604_2880_1_113 ec4604_2880_1_180 (ec4604_2880_1_803 P)) (ec4604_2880_1_580 P ec4604_2880_1_53 (ec4604_2880_1_297 P) ec4604_2880_1_329 (ec4604_2880_1_573 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec4604_2880_1_909 P)

theorem ec4604_2880_1_911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_568 P) (Nat.add ec4604_2880_1_133 ec4604_2880_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_568 P) ec4604_2880_1_113 (ec4604_2880_1_297 P) ec4604_2880_1_133 ec4604_2880_1_238 (ec4604_2880_1_581 P (nat_lit 1) ec4604_2880_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4604_2880_1_833 P)) (ec4604_2880_1_802 P) (ec4604_2880_1_910 P)

theorem ec4604_2880_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_568 P) (Nat.add ec4604_2880_1_397 ec4604_2880_1_327) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_568 P) ec4604_2880_1_397 ec4604_2880_1_327 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2880_1_568 P) (ec4604_2880_1_268 P) (ec4604_2880_1_297 P) ec4604_2880_1_305 ec4604_2880_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_2880_1_568 P) (ec4604_2880_1_77 P) ec4604_2880_1_134 ec4604_2880_1_211 ec4604_2880_1_167 (ec4604_2880_1_581 P ec4604_2880_1_16 (ec4604_2880_1_77 P) ec4604_2880_1_227 (ec4604_2880_1_804 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_2880_1_568 P) ec4604_2880_1_113 ec4604_2880_1_167 (ec4604_2880_1_575 P (nat_lit 1) ec4604_2880_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4604_2880_1_833 P)))) (ec4604_2880_1_802 P) (ec4604_2880_1_267 P)) (ec4604_2880_1_911 P)

theorem ec4604_2880_1_913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_2880_1_77 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4604_2880_1_297 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P) (Nat.add ec4604_2880_1_397 ec4604_2880_1_327) (ec4604_2880_1_77 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4604_2880_1_297 P)) (ec4604_2880_1_124 ec4604_2880_1_16) (Nat.mul (nat_lit 2) ec4604_2880_1_235) (ec4604_2880_1_575 P ec4604_2880_1_16 (ec4604_2880_1_77 P) ec4604_2880_1_227 (ec4604_2880_1_804 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_568 P) (ec4604_2880_1_297 P) ec4604_2880_1_235 (nat_lit 2) (ec4604_2880_1_581 P ec4604_2880_1_44 (ec4604_2880_1_297 P) (ec4604_2880_1_331 P) (ec4604_2880_1_569 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4604_2880_1_912 P)

theorem ec4604_2880_1_914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec4604_2880_1_77 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec4604_2880_1_297 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_52 (nat_lit 1) (ec4604_2880_1_77 P) (ec4604_2880_1_297 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_362 P) (ec4604_2880_1_77 P) (ec4604_2880_1_371 P) (ec4604_2880_1_877 P)) (ec4604_2880_1_913 P)

theorem ec4604_2880_1_915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) (Nat.add ec4604_2880_1_271 ec4604_2880_1_366) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_683 P (ec4604_2880_1_112 P) (ec4604_2880_1_505 P) ec4604_2880_1_271 ec4604_2880_1_366 (ec4604_2880_1_677 P ec4604_2880_1_84 (ec4604_2880_1_112 P) (ec4604_2880_1_607 P) (ec4604_2880_1_675 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_2880_1_676 P) (ec4604_2880_1_322 P) ec4604_2880_1_315 ec4604_2880_1_209 ec4604_2880_1_278 (ec4604_2880_1_679 P (nat_lit 1) (ec4604_2880_1_322 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40120)) (ec4604_2880_1_866 P)) (ec4604_2880_1_680 P ec4604_2880_1_302 ec4604_2880_1_256 (nat_lit 1) (ec4604_2880_1_679 P ec4604_2880_1_49 ec4604_2880_1_302 (ec4604_2880_1_431 P) (ec4604_2880_1_839 P)))) (ec4604_2880_1_914 P)

theorem ec4604_2880_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) (Nat.mul (Nat.succ (nat_lit 9)) ec4604_2880_1_494) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_686 P ec4604_2880_1_494 Bool.false (nat_lit 9) (ec4604_2880_1_915 P)

theorem ec4604_2880_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) (Nat.add ec4604_2880_1_400 ec4604_2880_1_516) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_682 P ec4604_2880_1_400 ec4604_2880_1_516 Bool.false Bool.false (ec4604_2880_1_686 P ec4604_2880_1_386 Bool.false (nat_lit 9) (ec4604_2880_1_683 P ec4604_2880_1_120 (ec4604_2880_1_112 P) ec4604_2880_1_265 ec4604_2880_1_275 (ec4604_2880_1_688 P ec4604_2880_1_74 ec4604_2880_1_233 (nat_lit 1000) (ec4604_2880_1_677 P ec4604_2880_1_5 ec4604_2880_1_74 (ec4604_2880_1_356 P) (ec4604_2880_1_859 P))) (ec4604_2880_1_679 P ec4604_2880_1_84 (ec4604_2880_1_112 P) (ec4604_2880_1_607 P) (ec4604_2880_1_675 P)) (ec4604_2880_1_888 P))) (ec4604_2880_1_916 P)

theorem ec4604_2880_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_676 P) (Nat.add ec4604_2880_1_389 ec4604_2880_1_653) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_682 P ec4604_2880_1_389 ec4604_2880_1_653 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_676 P) ec4604_2880_1_314 ec4604_2880_1_118 ec4604_2880_1_280 ec4604_2880_1_258 (ec4604_2880_1_688 P ec4604_2880_1_302 ec4604_2880_1_252 (nat_lit 10) (ec4604_2880_1_677 P ec4604_2880_1_49 ec4604_2880_1_302 (ec4604_2880_1_431 P) (ec4604_2880_1_839 P))) (ec4604_2880_1_727 P (nat_lit 7) (ec4604_2880_1_867 P)) ec4604_2880_1_882) (ec4604_2880_1_917 P)

theorem ec4604_2880_1_919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec4604_2880_1_125 (ec4604_2880_1_339 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P) (Nat.add ec4604_2880_1_389 ec4604_2880_1_653) ec4604_2880_1_125 (ec4604_2880_1_339 P) (Nat.mul (nat_lit 9993) ec4604_2880_1_229) (Nat.mul (nat_lit 10) ec4604_2880_1_212) (ec4604_2880_1_727 P (nat_lit 9993) (ec4604_2880_1_867 P)) (ec4604_2880_1_688 P (ec4604_2880_1_322 P) ec4604_2880_1_212 (nat_lit 10) (ec4604_2880_1_677 P (nat_lit 1) (ec4604_2880_1_322 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40120)) (ec4604_2880_1_866 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_918 P)

theorem ec4604_2880_1_920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_656 P) (Nat.add ec4604_2880_1_215 ec4604_2880_1_230) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_656 P) ec4604_2880_1_125 (ec4604_2880_1_339 P) ec4604_2880_1_215 ec4604_2880_1_230 (ec4604_2880_1_658 P ec4604_2880_1_74 ec4604_2880_1_137 (nat_lit 9993) (ec4604_2880_1_657 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40052)) (ec4604_2880_1_852 P))) (ec4604_2880_1_659 P (ec4604_2880_1_322 P) ec4604_2880_1_204 (nat_lit 10) (ec4604_2880_1_655 P ec4604_2880_1_28 (ec4604_2880_1_322 P) ec4604_2880_1_198 (ec4604_2880_1_830 P))) (ec4604_2880_1_919 P)

theorem ec4604_2880_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_656 P) ec4604_2880_1_357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_656 P) (Nat.add ec4604_2880_1_341 ec4604_2880_1_357) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_656 P) ec4604_2880_1_341 ec4604_2880_1_357 Bool.true Bool.false (ec4604_2880_1_920 P)

theorem ec4604_2880_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_656 P) (Nat.add ec4604_2880_1_341 ec4604_2880_1_357) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_921 P (ec4604_2880_1_908 P)

theorem ec4604_2880_1_923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec4604_2880_1_125 (ec4604_2880_1_390 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P) (Nat.add ec4604_2880_1_341 ec4604_2880_1_357) ec4604_2880_1_125 (ec4604_2880_1_390 P) (Nat.mul (nat_lit 9993) ec4604_2880_1_152) (Nat.mul (nat_lit 10) ec4604_2880_1_224) (ec4604_2880_1_659 P ec4604_2880_1_74 ec4604_2880_1_152 (nat_lit 9993) (ec4604_2880_1_655 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40052)) (ec4604_2880_1_852 P))) (ec4604_2880_1_658 P (ec4604_2880_1_381 P) ec4604_2880_1_224 (nat_lit 10) (ec4604_2880_1_657 P ec4604_2880_1_42 (ec4604_2880_1_381 P) (ec4604_2880_1_422 P) (ec4604_2880_1_654 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_922 P)

theorem ec4604_2880_1_924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.add ec4604_2880_1_239 ec4604_2880_1_292) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_722 P ec4604_2880_1_125 (ec4604_2880_1_390 P) ec4604_2880_1_239 ec4604_2880_1_292 (ec4604_2880_1_718 P ec4604_2880_1_74 ec4604_2880_1_197 (nat_lit 9993) (ec4604_2880_1_713 P (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 426120)) (ec4604_2880_1_870 P))) (ec4604_2880_1_721 P (ec4604_2880_1_381 P) ec4604_2880_1_274 (nat_lit 10) (ec4604_2880_1_712 P ec4604_2880_1_81 (ec4604_2880_1_381 P) ec4604_2880_1_528 (ec4604_2880_1_714 P))) (ec4604_2880_1_923 P)

theorem ec4604_2880_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.mul (Nat.succ (nat_lit 9)) ec4604_2880_1_388) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_717 P ec4604_2880_1_388 Bool.true (nat_lit 9) (ec4604_2880_1_924 P)

theorem ec4604_2880_1_926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) ec4604_2880_1_270 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.add ec4604_2880_1_402 ec4604_2880_1_270) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_719 P ec4604_2880_1_402 ec4604_2880_1_270 Bool.true Bool.true (ec4604_2880_1_925 P)

theorem ec4604_2880_1_927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.add ec4604_2880_1_402 ec4604_2880_1_270) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_926 P (ec4604_2880_1_717 P ec4604_2880_1_243 Bool.true (nat_lit 95449) (ec4604_2880_1_722 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_711 P)) (ec4604_2880_1_875 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec4604_2880_1_928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_711 P) (Nat.add ec4604_2880_1_533 ec4604_2880_1_537) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_719 P ec4604_2880_1_533 ec4604_2880_1_537 Bool.true Bool.true (ec4604_2880_1_719 P ec4604_2880_1_284 ec4604_2880_1_392 Bool.false Bool.true (ec4604_2880_1_717 P ec4604_2880_1_262 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_711 P) ec4604_2880_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_237 (nat_lit 0) (ec4604_2880_1_713 P ec4604_2880_1_33 ec4604_2880_1_106 ec4604_2880_1_207 (ec4604_2880_1_862 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2880_1_711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec4604_2880_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec4604_2880_1_717 P ec4604_2880_1_376 Bool.true (nat_lit 639) (ec4604_2880_1_722 P ec4604_2880_1_314 ec4604_2880_1_118 ec4604_2880_1_277 ec4604_2880_1_234 (ec4604_2880_1_718 P ec4604_2880_1_302 ec4604_2880_1_254 (nat_lit 10) (ec4604_2880_1_713 P ec4604_2880_1_46 ec4604_2880_1_302 ec4604_2880_1_332 (ec4604_2880_1_843 P))) (ec4604_2880_1_721 P ec4604_2880_1_74 ec4604_2880_1_203 (nat_lit 7) (ec4604_2880_1_875 P)) ec4604_2880_1_882))) (ec4604_2880_1_927 P)

theorem ec4604_2880_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec4604_2880_1_382 (ec4604_2880_1_381 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P) (Nat.add ec4604_2880_1_533 ec4604_2880_1_537) ec4604_2880_1_382 (ec4604_2880_1_381 P) (Nat.add ec4604_2880_1_226 ec4604_2880_1_272) (ec4604_2880_1_175 ec4604_2880_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_2880_1_711 P) ec4604_2880_1_106 ec4604_2880_1_324 ec4604_2880_1_226 ec4604_2880_1_272 (ec4604_2880_1_712 P ec4604_2880_1_33 ec4604_2880_1_106 ec4604_2880_1_207 (ec4604_2880_1_862 P)) (ec4604_2880_1_721 P ec4604_2880_1_302 ec4604_2880_1_255 (nat_lit 64) (ec4604_2880_1_712 P ec4604_2880_1_46 ec4604_2880_1_302 ec4604_2880_1_332 (ec4604_2880_1_843 P)))) (ec4604_2880_1_713 P ec4604_2880_1_81 (ec4604_2880_1_381 P) ec4604_2880_1_528 (ec4604_2880_1_714 P)) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_928 P)

theorem ec4604_2880_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2880_1_372 P) ec4604_2880_1_103 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_906 P (ec4604_2880_1_929 P)

theorem ec4604_2880_1_931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec4604_2880_1_103 (ec4604_2880_1_372 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec4604_2880_1_372 P) ec4604_2880_1_103 (ec4604_2880_1_930 P)

theorem ec4604_2880_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @LT.lt.{0} Real Real.instLT (ec4604_2880_1_933 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec4604_2880_1_933 P i))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor (ec4604_2880_1_933 P i)).2

theorem ec4604_2880_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_300 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_300 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)

theorem ec4604_2880_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE ec4604_2880_1_72 (@Max.max.{0} Real Real.instMax (ec4604_2880_1_933 P i) ec4604_2880_1_72)) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_933 P i) ec4604_2880_1_72 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec4604_2880_1_933 P i) ec4604_2880_1_72) ec4604_2880_1_72) (@LE.le.{0} Real Real.instLE ec4604_2880_1_72 (ec4604_2880_1_933 P i) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec4604_2880_1_933 P i) ec4604_2880_1_72) (ec4604_2880_1_933 P i))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec4604_2880_1_933 P i) ec4604_2880_1_72).2

theorem ec4604_2880_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_300 P) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_300 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_26 i) → @LE.le.{0} Real Real.instLE (ec4604_2880_1_26 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_300 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_300 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_2880_1_943 P i).2.2.2.2

theorem ec4604_2880_1_971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_941 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_941 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_2880_1_941 P i)).2.1 (ec4604_2880_1_946 P i).1

theorem ec4604_2880_1_975 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i)

theorem ec4604_2880_1_977 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) ec4604_2880_1_100 (ec4604_2880_1_972 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i)

theorem ec4604_2880_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec4604_2880_1_933 P i) ec4604_2880_1_72) (ec4604_2880_1_933 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_2880_1_946 P i).2.2 ((ec4604_2880_1_949 P i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_300 P) (ec4604_2880_1_309 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1)

theorem ec4604_2880_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (nat_lit 3) (ec4604_2880_1_26 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ @id.{0} (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (nat_lit 3) (ec4604_2880_1_26 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here.{0} Nat ec4604_2880_1_24 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (nat_lit 3) (ec4604_2880_1_26 i)) (ec4604_2880_1_401 P) i genericMarker.1.2.1.1.1.1)

theorem ec4604_2880_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_328 P (nat_lit 2) (ec4604_2880_1_26 i) (ec4604_2880_1_984 P i genericMarker)

theorem ec4604_2880_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_941 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_933 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec4604_2880_1_941 P i) (ec4604_2880_1_933 P i) (ec4604_2880_1_983 P i)

theorem ec4604_2880_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_26 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_335 P (ec4604_2880_1_26 i) (ec4604_2880_1_886 P) (ec4604_2880_1_336 P (nat_lit 3) (ec4604_2880_1_26 i) (ec4604_2880_1_984 P i genericMarker))

theorem ec4604_2880_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_934 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_328 P (nat_lit 1) (ec4604_2880_1_934 i) (ec4604_2880_1_988 P i genericMarker)

theorem ec4604_2880_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (ec4604_2880_1_943 P i).1 (ec4604_2880_1_309 P) (ec4604_2880_1_991 P i genericMarker)

theorem ec4604_2880_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_934 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_335 P (ec4604_2880_1_934 i) (ec4604_2880_1_886 P) (ec4604_2880_1_336 P (nat_lit 2) (ec4604_2880_1_934 i) (ec4604_2880_1_988 P i genericMarker))

theorem ec4604_2880_1_1000 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) ec4604_2880_1_54 (ec4604_2880_1_954 i) :=
  fun (i : Nat) ↦ ec4604_2880_1_975 i ec4604_2880_1_54 (ec4604_2880_1_935 i) (ec4604_2880_1_954 i) (ec4604_2880_1_977 i)

theorem ec4604_2880_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_300 P) (ec4604_2880_1_26 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_300 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (ec4604_2880_1_949 P i).2.2.2.2.2.2.1 (ec4604_2880_1_996 P i genericMarker)

theorem ec4604_2880_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_313 P) (ec4604_2880_1_953 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_336 P (nat_lit 0) (ec4604_2880_1_953 i) (ec4604_2880_1_328 P (nat_lit 0) (ec4604_2880_1_945 i) (ec4604_2880_1_993 P i genericMarker))

theorem ec4604_2880_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_934 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_934 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_2880_1_934 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_934 i) (ec4604_2880_1_997 P i genericMarker))

theorem ec4604_2880_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_932 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec4604_2880_1_932 i) (ec4604_2880_1_26 i) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2880_1_291 (ec4604_2880_1_26 i) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5))) (@Eq.refl.{1} Bool Bool.true)).1 (ec4604_2880_1_991 P i genericMarker)

theorem ec4604_2880_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_945 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_945 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_2880_1_945 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_945 i) (ec4604_2880_1_335 P (ec4604_2880_1_945 i) (ec4604_2880_1_886 P) (ec4604_2880_1_336 P (nat_lit 1) (ec4604_2880_1_945 i) (ec4604_2880_1_993 P i genericMarker))))

theorem ec4604_2880_1_1018 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) ec4604_2880_1_30 ec4604_2880_1_166 :=
  fun (i : Nat) ↦ ec4604_2880_1_975 i ec4604_2880_1_30 (ec4604_2880_1_934 i) ec4604_2880_1_166 (ec4604_2880_1_1000 i)

theorem ec4604_2880_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)

theorem ec4604_2880_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)

theorem ec4604_2880_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_396 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)

theorem ec4604_2880_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_396 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)

theorem ec4604_2880_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_1028 P i)

theorem ec4604_2880_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)

theorem ec4604_2880_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_438 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)

theorem ec4604_2880_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)

theorem ec4604_2880_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_438 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)

theorem ec4604_2880_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_2880_1_1054 P i)

theorem ec4604_2880_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) ec4604_2880_1_302 ec4604_2880_1_513 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4604_2880_1_302) (Nat.mul n ec4604_2880_1_513) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1060 P i ec4604_2880_1_302 ec4604_2880_1_513

theorem ec4604_2880_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec4604_2880_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1060 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_518

theorem ec4604_2880_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_385 (ec4604_2880_1_1017 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_385 (ec4604_2880_1_942 P i) (ec4604_2880_1_1017 P i) (ec4604_2880_1_1023 P i)

theorem ec4604_2880_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_429 (ec4604_2880_1_1051 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_429 (ec4604_2880_1_942 P i) (ec4604_2880_1_1051 P i) (ec4604_2880_1_1056 P i)

theorem ec4604_2880_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_377 (ec4604_2880_1_1013 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_377 (ec4604_2880_1_297 P) (ec4604_2880_1_1013 P i) (ec4604_2880_1_1070 P i)

theorem ec4604_2880_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_408 (ec4604_2880_1_1050 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_408 (ec4604_2880_1_375 P) (ec4604_2880_1_1050 P i) (ec4604_2880_1_1072 P i)

theorem ec4604_2880_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_363 (ec4604_2880_1_1009 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_363 (ec4604_2880_1_933 P i) (ec4604_2880_1_1009 P i) (ec4604_2880_1_1073 P i)

theorem ec4604_2880_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)) (ec4604_2880_1_933 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_396 ec4604_2880_1_363) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1031 P i ec4604_2880_1_363 (ec4604_2880_1_933 P i) (ec4604_2880_1_1009 P i) (ec4604_2880_1_1073 P i)

theorem ec4604_2880_1_1079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_395 (ec4604_2880_1_1019 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_395 (ec4604_2880_1_950 P i) (ec4604_2880_1_1019 P i) (ec4604_2880_1_1075 P i)

theorem ec4604_2880_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_350 (ec4604_2880_1_1003 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_350 (ec4604_2880_1_941 P i) (ec4604_2880_1_1003 P i) (ec4604_2880_1_1076 P i)

theorem ec4604_2880_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_343 (ec4604_2880_1_998 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_343 (ec4604_2880_1_372 P) (ec4604_2880_1_998 P i) (ec4604_2880_1_1081 P i)

theorem ec4604_2880_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_384 (ec4604_2880_1_1016 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_384 (ec4604_2880_1_294 P) (ec4604_2880_1_1016 P i) (ec4604_2880_1_1079 P i)

theorem ec4604_2880_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_326 (ec4604_2880_1_994 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_326 (ec4604_2880_1_944 P i) (ec4604_2880_1_994 P i) (ec4604_2880_1_1082 P i)

theorem ec4604_2880_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_378 (ec4604_2880_1_1012 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_378 (ec4604_2880_1_391 P) (ec4604_2880_1_1012 P i) (ec4604_2880_1_1084 P i)

theorem ec4604_2880_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_296 (ec4604_2880_1_987 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_296 (ec4604_2880_1_956 P i) (ec4604_2880_1_987 P i) (ec4604_2880_1_1085 P i)

theorem ec4604_2880_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_289 (ec4604_2880_1_973 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_289 (ec4604_2880_1_953 i) (ec4604_2880_1_973 P i) (ec4604_2880_1_1089 P i)

theorem ec4604_2880_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_367 (ec4604_2880_1_1010 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_367 ec4604_2880_1_39 (ec4604_2880_1_1010 P i) (ec4604_2880_1_1087 P i)

theorem ec4604_2880_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_273 (ec4604_2880_1_959 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_273 (ec4604_2880_1_945 i) (ec4604_2880_1_959 P i) (ec4604_2880_1_1090 P i)

theorem ec4604_2880_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_263 (ec4604_2880_1_778 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_263 (ec4604_2880_1_934 i) (ec4604_2880_1_778 P) (ec4604_2880_1_1094 P i)

theorem ec4604_2880_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_352 (ec4604_2880_1_1001 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_352 (ec4604_2880_1_961 P i) (ec4604_2880_1_1001 P i) (ec4604_2880_1_1092 P i)

theorem ec4604_2880_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_244 (ec4604_2880_1_726 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_244 (ec4604_2880_1_313 P) (ec4604_2880_1_726 P) (ec4604_2880_1_1096 P i)

theorem ec4604_2880_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)) (ec4604_2880_1_313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_396 ec4604_2880_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1031 P i ec4604_2880_1_244 (ec4604_2880_1_313 P) (ec4604_2880_1_726 P) (ec4604_2880_1_1096 P i)

theorem ec4604_2880_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_340 (ec4604_2880_1_992 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_340 (ec4604_2880_1_968 P i) (ec4604_2880_1_992 P i) (ec4604_2880_1_1097 P i)

theorem ec4604_2880_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_218 (ec4604_2880_1_685 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_218 (ec4604_2880_1_77 P) (ec4604_2880_1_685 P) (ec4604_2880_1_1099 P i)

theorem ec4604_2880_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_158 (ec4604_2880_1_648 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_158 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_648 P) (ec4604_2880_1_1104 P i)

theorem ec4604_2880_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_325 (ec4604_2880_1_989 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_325 (ec4604_2880_1_322 P) (ec4604_2880_1_989 P i) (ec4604_2880_1_1102 P i)

theorem ec4604_2880_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_90 (ec4604_2880_1_542 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_90 (ec4604_2880_1_295 P) (ec4604_2880_1_542 P) (ec4604_2880_1_1105 P i)

theorem ec4604_2880_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_307 (ec4604_2880_1_985 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_307 (ec4604_2880_1_359 P) (ec4604_2880_1_985 P i) (ec4604_2880_1_1107 P i)

theorem ec4604_2880_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_62 (ec4604_2880_1_421 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_62 ec4604_2880_1_113 (ec4604_2880_1_421 P) (ec4604_2880_1_1109 P i)

theorem ec4604_2880_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) ec4604_2880_1_15 ec4604_2880_1_191 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1024 P i ec4604_2880_1_15 (ec4604_2880_1_321 P) ec4604_2880_1_191 (ec4604_2880_1_1111 P i)

theorem ec4604_2880_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_290 (ec4604_2880_1_982 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_290 (ec4604_2880_1_374 P) (ec4604_2880_1_982 P i) (ec4604_2880_1_1110 P i)

theorem ec4604_2880_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2880_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_396 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1029 P i (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 174224571863520106484209205166961745461408)) (ec4604_2880_1_1113 P i)

theorem ec4604_2880_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_396 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1031 P i (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 174224571863520106484209205166961745461408)) (ec4604_2880_1_1113 P i)

theorem ec4604_2880_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_276 (ec4604_2880_1_969 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_276 (ec4604_2880_1_935 i) (ec4604_2880_1_969 P i) (ec4604_2880_1_1115 P i)

theorem ec4604_2880_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1028 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_2880_1_74) (Nat.mul (nat_lit 1048576) ec4604_2880_1_414) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1046 P i ec4604_2880_1_74 ec4604_2880_1_414 (nat_lit 1048576) (ec4604_2880_1_1119 P i)

theorem ec4604_2880_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_257 (ec4604_2880_1_958 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_257 (ec4604_2880_1_112 P) (ec4604_2880_1_958 P i) (ec4604_2880_1_1120 P i)

theorem ec4604_2880_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_223 (ec4604_2880_1_784 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_223 (ec4604_2880_1_934 i) (ec4604_2880_1_784 P) (ec4604_2880_1_1123 P i)

theorem ec4604_2880_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_202 (ec4604_2880_1_725 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_202 (ec4604_2880_1_381 P) (ec4604_2880_1_725 P) (ec4604_2880_1_1124 P i)

theorem ec4604_2880_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_438 ec4604_2880_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1057 P i ec4604_2880_1_141 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_687 P) (ec4604_2880_1_1125 P i)

theorem ec4604_2880_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_141 (ec4604_2880_1_687 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_141 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_687 P) (ec4604_2880_1_1125 P i)

theorem ec4604_2880_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_88 (ec4604_2880_1_604 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_88 ec4604_2880_1_302 (ec4604_2880_1_604 P) (ec4604_2880_1_1127 P i)

theorem ec4604_2880_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)) ec4604_2880_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_438 ec4604_2880_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1057 P i ec4604_2880_1_88 ec4604_2880_1_302 (ec4604_2880_1_604 P) (ec4604_2880_1_1127 P i)

theorem ec4604_2880_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec4604_2880_1_302) (Nat.mul (nat_lit 1) ec4604_2880_1_513) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1068 P i (nat_lit 1) (ec4604_2880_1_1129 P i)

theorem ec4604_2880_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_58 (ec4604_2880_1_428 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_58 (ec4604_2880_1_295 P) (ec4604_2880_1_428 P) (ec4604_2880_1_1128 P i)

theorem ec4604_2880_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) ec4604_2880_1_32 ec4604_2880_1_184 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1053 P i ec4604_2880_1_32 (ec4604_2880_1_321 P) ec4604_2880_1_184 (ec4604_2880_1_1131 P i)

theorem ec4604_2880_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)) ec4604_2880_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_438 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1057 P i (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164999600)) (ec4604_2880_1_1132 P i)

theorem ec4604_2880_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_775 ec4604_2880_1_782) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_775 ec4604_2880_1_782 Bool.true Bool.true (ec4604_2880_1_1034 P i ec4604_2880_1_771 Bool.true (nat_lit 524287) (ec4604_2880_1_1035 P i (ec4604_2880_1_955 i) (ec4604_2880_1_940 i) ec4604_2880_1_549 ec4604_2880_1_667 (ec4604_2880_1_1049 P i (ec4604_2880_1_945 i) ec4604_2880_1_538 (nat_lit 65536) (ec4604_2880_1_1029 P i ec4604_2880_1_273 (ec4604_2880_1_945 i) (ec4604_2880_1_959 P i) (ec4604_2880_1_1090 P i))) (ec4604_2880_1_1033 P i (ec4604_2880_1_934 i) ec4604_2880_1_116 ec4604_2880_1_517 ec4604_2880_1_427 (ec4604_2880_1_1031 P i ec4604_2880_1_263 (ec4604_2880_1_934 i) (ec4604_2880_1_778 P) (ec4604_2880_1_1094 P i)) (ec4604_2880_1_1121 P i)) (ec4604_2880_1_1006 P i genericMarker))) (ec4604_2880_1_1034 P i ec4604_2880_1_777 Bool.true (nat_lit 34359738367) (ec4604_2880_1_1035 P i (ec4604_2880_1_962 i) (ec4604_2880_1_951 i) ec4604_2880_1_559 ec4604_2880_1_670 (ec4604_2880_1_1049 P i (ec4604_2880_1_953 i) ec4604_2880_1_546 (nat_lit 65536) (ec4604_2880_1_1029 P i ec4604_2880_1_289 (ec4604_2880_1_953 i) (ec4604_2880_1_973 P i) (ec4604_2880_1_1089 P i))) (ec4604_2880_1_1033 P i (ec4604_2880_1_945 i) ec4604_2880_1_116 ec4604_2880_1_530 ec4604_2880_1_427 (ec4604_2880_1_1031 P i ec4604_2880_1_273 (ec4604_2880_1_945 i) (ec4604_2880_1_959 P i) (ec4604_2880_1_1090 P i)) (ec4604_2880_1_1121 P i)) (ec4604_2880_1_1014 P i genericMarker)))

theorem ec4604_2880_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_813 ec4604_2880_1_735) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_813 ec4604_2880_1_735 Bool.false Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_812 Bool.false (nat_lit 25599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4604_2880_1_1054 P i) (ec4604_2880_1_935 i) (ec4604_2880_1_939 i) ec4604_2880_1_563 ec4604_2880_1_747 (ec4604_2880_1_1055 P i ec4604_2880_1_276 (ec4604_2880_1_935 i) (ec4604_2880_1_969 P i) (ec4604_2880_1_1115 P i)) (ec4604_2880_1_1059 P i (ec4604_2880_1_934 i) ec4604_2880_1_39 ec4604_2880_1_548 ec4604_2880_1_620 (ec4604_2880_1_1057 P i ec4604_2880_1_223 (ec4604_2880_1_934 i) (ec4604_2880_1_784 P) (ec4604_2880_1_1123 P i)) (ec4604_2880_1_1057 P i ec4604_2880_1_367 ec4604_2880_1_39 (ec4604_2880_1_1010 P i) (ec4604_2880_1_1087 P i))) (ec4604_2880_1_1007 P i genericMarker))) (ec4604_2880_1_1066 P i ec4604_2880_1_732 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_322 P) (ec4604_2880_1_381 P) ec4604_2880_1_599 ec4604_2880_1_540 (ec4604_2880_1_1055 P i ec4604_2880_1_325 (ec4604_2880_1_322 P) (ec4604_2880_1_989 P i) (ec4604_2880_1_1102 P i)) (ec4604_2880_1_1057 P i ec4604_2880_1_202 (ec4604_2880_1_381 P) (ec4604_2880_1_725 P) (ec4604_2880_1_1124 P i)) (ec4604_2880_1_901 P)))

theorem ec4604_2880_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_681 ec4604_2880_1_710) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_681 ec4604_2880_1_710 Bool.false Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_671 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_295 P) (ec4604_2880_1_321 P) ec4604_2880_1_496 ec4604_2880_1_472 (ec4604_2880_1_1055 P i ec4604_2880_1_58 (ec4604_2880_1_295 P) (ec4604_2880_1_428 P) (ec4604_2880_1_1128 P i)) (ec4604_2880_1_1057 P i ec4604_2880_1_32 (ec4604_2880_1_321 P) ec4604_2880_1_184 (ec4604_2880_1_1131 P i)) (ec4604_2880_1_310 P))) (ec4604_2880_1_1066 P i ec4604_2880_1_703 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_48 P) (ec4604_2880_1_295 P) ec4604_2880_1_534 ec4604_2880_1_501 (ec4604_2880_1_1063 P i (ec4604_2880_1_40 P) ec4604_2880_1_534 (ec4604_2880_1_1069 P i (nat_lit 10) (ec4604_2880_1_1126 P i))) (ec4604_2880_1_1057 P i ec4604_2880_1_58 (ec4604_2880_1_295 P) (ec4604_2880_1_428 P) (ec4604_2880_1_1128 P i)) (ec4604_2880_1_554 P)))

theorem ec4604_2880_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_836 ec4604_2880_1_853) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_836 ec4604_2880_1_853 Bool.false Bool.true (ec4604_2880_1_1048 P i ec4604_2880_1_764 ec4604_2880_1_759 Bool.false Bool.false (ec4604_2880_1_1034 P i ec4604_2880_1_754 Bool.false (nat_lit 7) (ec4604_2880_1_1044 P i (ec4604_2880_1_941 P i) (ec4604_2880_1_933 P i) ec4604_2880_1_595 ec4604_2880_1_598 (ec4604_2880_1_1029 P i ec4604_2880_1_350 (ec4604_2880_1_941 P i) (ec4604_2880_1_1003 P i) (ec4604_2880_1_1076 P i)) (ec4604_2880_1_1078 P i) (ec4604_2880_1_983 P i))) (ec4604_2880_1_1034 P i ec4604_2880_1_745 Bool.false (nat_lit 524287) (ec4604_2880_1_1038 P i (ec4604_2880_1_942 P i) (ec4604_2880_1_956 P i) ec4604_2880_1_619 ec4604_2880_1_558 (ec4604_2880_1_1029 P i ec4604_2880_1_385 (ec4604_2880_1_942 P i) (ec4604_2880_1_1017 P i) (ec4604_2880_1_1023 P i)) (ec4604_2880_1_1031 P i ec4604_2880_1_296 (ec4604_2880_1_956 P i) (ec4604_2880_1_987 P i) (ec4604_2880_1_1085 P i)) (ec4604_2880_1_990 P i)))) (ec4604_2880_1_1048 P i ec4604_2880_1_796 ec4604_2880_1_824 Bool.false Bool.true (ec4604_2880_1_1034 P i ec4604_2880_1_791 Bool.false (nat_lit 524287) (ec4604_2880_1_1038 P i (ec4604_2880_1_947 P i) (ec4604_2880_1_942 P i) ec4604_2880_1_665 ec4604_2880_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_2880_1_1028 P i) (ec4604_2880_1_321 P) (ec4604_2880_1_934 i) ec4604_2880_1_426 ec4604_2880_1_520 (ec4604_2880_1_1029 P i ec4604_2880_1_15 (ec4604_2880_1_321 P) ec4604_2880_1_191 (ec4604_2880_1_1111 P i)) (ec4604_2880_1_1029 P i ec4604_2880_1_263 (ec4604_2880_1_934 i) (ec4604_2880_1_778 P) (ec4604_2880_1_1094 P i))) (ec4604_2880_1_1031 P i ec4604_2880_1_385 (ec4604_2880_1_942 P i) (ec4604_2880_1_1017 P i) (ec4604_2880_1_1023 P i)) (ec4604_2880_1_1004 P i genericMarker))) (ec4604_2880_1_1048 P i ec4604_2880_1_761 ec4604_2880_1_709 Bool.false Bool.true (ec4604_2880_1_1034 P i ec4604_2880_1_752 Bool.false (nat_lit 2361183241434817363967) (ec4604_2880_1_1044 P i (ec4604_2880_1_372 P) (ec4604_2880_1_297 P) ec4604_2880_1_574 ec4604_2880_1_608 (ec4604_2880_1_1029 P i ec4604_2880_1_343 (ec4604_2880_1_372 P) (ec4604_2880_1_998 P i) (ec4604_2880_1_1081 P i)) (ec4604_2880_1_1031 P i ec4604_2880_1_377 (ec4604_2880_1_297 P) (ec4604_2880_1_1013 P i) (ec4604_2880_1_1070 P i)) (ec4604_2880_1_897 P))) (ec4604_2880_1_1034 P i ec4604_2880_1_701 Bool.true (nat_lit 2361183241434817363967) (ec4604_2880_1_1035 P i ec4604_2880_1_103 (ec4604_2880_1_372 P) ec4604_2880_1_420 ec4604_2880_1_579 (ec4604_2880_1_1049 P i ec4604_2880_1_74 ec4604_2880_1_410 (nat_lit 18446744073709551616) (ec4604_2880_1_1118 P i)) (ec4604_2880_1_1031 P i ec4604_2880_1_343 (ec4604_2880_1_372 P) (ec4604_2880_1_998 P i) (ec4604_2880_1_1081 P i)) (ec4604_2880_1_931 P)))))

theorem ec4604_2880_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_768 ec4604_2880_1_840) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_768 ec4604_2880_1_840 Bool.true Bool.true (ec4604_2880_1_1048 P i ec4604_2880_1_697 ec4604_2880_1_447 Bool.false Bool.true (ec4604_2880_1_1034 P i ec4604_2880_1_689 Bool.false (nat_lit 4) (ec4604_2880_1_1041 P i (ec4604_2880_1_37 P) (ec4604_2880_1_313 P) ec4604_2880_1_492 ec4604_2880_1_514 (ec4604_2880_1_1049 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_482 (nat_lit 1048576) (ec4604_2880_1_1029 P i ec4604_2880_1_158 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_648 P) (ec4604_2880_1_1104 P i))) (ec4604_2880_1_1100 P i) (ec4604_2880_1_750 P))) (ec4604_2880_1_1034 P i ec4604_2880_1_418 Bool.true (nat_lit 43556142965880026611607527793020388769775) (ec4604_2880_1_1035 P i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_1028 P i)) (ec4604_2880_1_1119 P i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec4604_2880_1_1048 P i ec4604_2880_1_723 ec4604_2880_1_798 Bool.true Bool.true (ec4604_2880_1_1034 P i ec4604_2880_1_720 Bool.true (nat_lit 2251799813685247) (ec4604_2880_1_1035 P i (ec4604_2880_1_313 P) (ec4604_2880_1_953 i) ec4604_2880_1_508 ec4604_2880_1_550 (ec4604_2880_1_1029 P i ec4604_2880_1_244 (ec4604_2880_1_313 P) (ec4604_2880_1_726 P) (ec4604_2880_1_1096 P i)) (ec4604_2880_1_1031 P i ec4604_2880_1_289 (ec4604_2880_1_953 i) (ec4604_2880_1_973 P i) (ec4604_2880_1_1089 P i)) (ec4604_2880_1_1005 P i genericMarker))) (ec4604_2880_1_1034 P i ec4604_2880_1_794 Bool.true (nat_lit 15) (ec4604_2880_1_1035 P i (ec4604_2880_1_933 P i) (ec4604_2880_1_948 P i) ec4604_2880_1_600 ec4604_2880_1_690 (ec4604_2880_1_1029 P i ec4604_2880_1_363 (ec4604_2880_1_933 P i) (ec4604_2880_1_1009 P i) (ec4604_2880_1_1073 P i)) (ec4604_2880_1_1033 P i (ec4604_2880_1_944 P i) ec4604_2880_1_74 ec4604_2880_1_562 ec4604_2880_1_414 (ec4604_2880_1_1031 P i ec4604_2880_1_326 (ec4604_2880_1_944 P i) (ec4604_2880_1_994 P i) (ec4604_2880_1_1082 P i)) (ec4604_2880_1_1119 P i)) (ec4604_2880_1_938 P i))))

theorem ec4604_2880_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) ec4604_2880_1_857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_856 ec4604_2880_1_857) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_856 ec4604_2880_1_857 Bool.true Bool.false (ec4604_2880_1_1141 P i genericMarker)

theorem ec4604_2880_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_699 ec4604_2880_1_829) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_699 ec4604_2880_1_829 Bool.true Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_691 Bool.true (nat_lit 1106) (ec4604_2880_1_1062 P i ec4604_2880_1_316 ec4604_2880_1_119 ec4604_2880_1_521 ec4604_2880_1_474 (ec4604_2880_1_1065 P i ec4604_2880_1_302 ec4604_2880_1_515 (nat_lit 100) (ec4604_2880_1_1055 P i ec4604_2880_1_88 ec4604_2880_1_302 (ec4604_2880_1_604 P) (ec4604_2880_1_1127 P i))) (ec4604_2880_1_1060 P i ec4604_2880_1_74 ec4604_2880_1_452 (nat_lit 70) (ec4604_2880_1_1133 P i)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec4604_2880_1_1064 P i ec4604_2880_1_749 ec4604_2880_1_734 Bool.false Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_740 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_359 P) (ec4604_2880_1_374 P) ec4604_2880_1_597 ec4604_2880_1_578 (ec4604_2880_1_1055 P i ec4604_2880_1_307 (ec4604_2880_1_359 P) (ec4604_2880_1_985 P i) (ec4604_2880_1_1107 P i)) (ec4604_2880_1_1057 P i ec4604_2880_1_290 (ec4604_2880_1_374 P) (ec4604_2880_1_982 P i) (ec4604_2880_1_1110 P i)) (ec4604_2880_1_370 P))) (ec4604_2880_1_1066 P i ec4604_2880_1_729 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_35 P) (ec4604_2880_1_359 P) ec4604_2880_1_536 ec4604_2880_1_594 (ec4604_2880_1_1065 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_523 (nat_lit 1000) (ec4604_2880_1_1055 P i ec4604_2880_1_141 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_687 P) (ec4604_2880_1_1125 P i))) (ec4604_2880_1_1057 P i ec4604_2880_1_307 (ec4604_2880_1_359 P) (ec4604_2880_1_985 P i) (ec4604_2880_1_1107 P i)) (ec4604_2880_1_582 P))))

theorem ec4604_2880_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_767 ec4604_2880_1_815) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_767 ec4604_2880_1_815 Bool.false Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_766 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2880_1_36 P)) (ec4604_2880_1_375 P) ec4604_2880_1_532 ec4604_2880_1_639 (ec4604_2880_1_1063 P i (ec4604_2880_1_36 P) ec4604_2880_1_532 (ec4604_2880_1_1069 P i (nat_lit 400) (ec4604_2880_1_1126 P i))) (ec4604_2880_1_1057 P i ec4604_2880_1_408 (ec4604_2880_1_375 P) (ec4604_2880_1_1050 P i) (ec4604_2880_1_1072 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2880_1_375 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 400) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_2880_1_312 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec4604_2880_1_293 Bool.false (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 400))))))) (ec4604_2880_1_1137 P i)

theorem ec4604_2880_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_827 ec4604_2880_1_807) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_827 ec4604_2880_1_807 Bool.false Bool.false (ec4604_2880_1_1048 P i ec4604_2880_1_788 ec4604_2880_1_650 Bool.false Bool.false (ec4604_2880_1_1034 P i ec4604_2880_1_786 Bool.false (nat_lit 2361183241434817363967) (ec4604_2880_1_1044 P i (ec4604_2880_1_297 P) (ec4604_2880_1_268 P) ec4604_2880_1_610 ec4604_2880_1_660 (ec4604_2880_1_1029 P i ec4604_2880_1_377 (ec4604_2880_1_297 P) (ec4604_2880_1_1013 P i) (ec4604_2880_1_1070 P i)) (ec4604_2880_1_1033 P i (ec4604_2880_1_77 P) ec4604_2880_1_134 ec4604_2880_1_495 ec4604_2880_1_440 (ec4604_2880_1_1031 P i ec4604_2880_1_218 (ec4604_2880_1_77 P) (ec4604_2880_1_685 P) (ec4604_2880_1_1099 P i)) (ec4604_2880_1_1029 P i ec4604_2880_1_62 ec4604_2880_1_113 (ec4604_2880_1_421 P) (ec4604_2880_1_1109 P i))) (ec4604_2880_1_267 P))) (ec4604_2880_1_1034 P i ec4604_2880_1_647 Bool.false (nat_lit 524287) (ec4604_2880_1_1038 P i (ec4604_2880_1_295 P) (ec4604_2880_1_321 P) ec4604_2880_1_454 ec4604_2880_1_433 (ec4604_2880_1_1029 P i ec4604_2880_1_90 (ec4604_2880_1_295 P) (ec4604_2880_1_542 P) (ec4604_2880_1_1105 P i)) (ec4604_2880_1_1031 P i ec4604_2880_1_15 (ec4604_2880_1_321 P) ec4604_2880_1_191 (ec4604_2880_1_1111 P i)) (ec4604_2880_1_310 P)))) (ec4604_2880_1_1048 P i ec4604_2880_1_643 ec4604_2880_1_673 Bool.false Bool.false (ec4604_2880_1_1034 P i ec4604_2880_1_636 Bool.false (nat_lit 2361183241434817363967) (ec4604_2880_1_1038 P i ec4604_2880_1_74 ec4604_2880_1_113 ec4604_2880_1_410 ec4604_2880_1_441 (ec4604_2880_1_1118 P i) (ec4604_2880_1_1031 P i ec4604_2880_1_62 ec4604_2880_1_113 (ec4604_2880_1_421 P) (ec4604_2880_1_1109 P i)) ec4604_2880_1_334)) (ec4604_2880_1_1034 P i ec4604_2880_1_663 Bool.false (nat_lit 524287) (ec4604_2880_1_1038 P i (ec4604_2880_1_48 P) (ec4604_2880_1_295 P) ec4604_2880_1_506 ec4604_2880_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_2880_1_1028 P i) (ec4604_2880_1_40 P) ec4604_2880_1_506 (ec4604_2880_1_1046 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_471 (nat_lit 10) (ec4604_2880_1_1031 P i ec4604_2880_1_158 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_648 P) (ec4604_2880_1_1104 P i)))) (ec4604_2880_1_1031 P i ec4604_2880_1_90 (ec4604_2880_1_295 P) (ec4604_2880_1_542 P) (ec4604_2880_1_1105 P i)) (ec4604_2880_1_554 P))))

theorem ec4604_2880_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_811 ec4604_2880_1_847) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_811 ec4604_2880_1_847 Bool.false Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_810 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_947 P i) (ec4604_2880_1_942 P i) ec4604_2880_1_700 ec4604_2880_1_642 (ec4604_2880_1_1067 P i (ec4604_2880_1_321 P) (ec4604_2880_1_934 i) ec4604_2880_1_478 ec4604_2880_1_545 (ec4604_2880_1_1055 P i ec4604_2880_1_32 (ec4604_2880_1_321 P) ec4604_2880_1_184 (ec4604_2880_1_1131 P i)) (ec4604_2880_1_1055 P i ec4604_2880_1_223 (ec4604_2880_1_934 i) (ec4604_2880_1_784 P) (ec4604_2880_1_1123 P i))) (ec4604_2880_1_1057 P i ec4604_2880_1_429 (ec4604_2880_1_942 P i) (ec4604_2880_1_1051 P i) (ec4604_2880_1_1056 P i)) (ec4604_2880_1_1004 P i genericMarker))) (ec4604_2880_1_1136 P i genericMarker)

theorem ec4604_2880_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_838 ec4604_2880_1_845) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_838 ec4604_2880_1_845 Bool.true Bool.true (ec4604_2880_1_1048 P i ec4604_2880_1_705 ec4604_2880_1_801 Bool.false Bool.true (ec4604_2880_1_1034 P i ec4604_2880_1_696 Bool.false (nat_lit 2251799813685242) (ec4604_2880_1_1041 P i (ec4604_2880_1_121 P) (ec4604_2880_1_313 P) ec4604_2880_1_510 ec4604_2880_1_514 (ec4604_2880_1_1049 P i (ec4604_2880_1_77 P) ec4604_2880_1_497 (nat_lit 1048576) (ec4604_2880_1_1029 P i ec4604_2880_1_218 (ec4604_2880_1_77 P) (ec4604_2880_1_685 P) (ec4604_2880_1_1099 P i))) (ec4604_2880_1_1100 P i) (ec4604_2880_1_765 P))) (ec4604_2880_1_1034 P i ec4604_2880_1_792 Bool.true (nat_lit 7) (ec4604_2880_1_1035 P i (ec4604_2880_1_964 P i) (ec4604_2880_1_957 P i) ec4604_2880_1_560 ec4604_2880_1_706 (ec4604_2880_1_1049 P i (ec4604_2880_1_956 P i) ec4604_2880_1_557 (nat_lit 65536) (ec4604_2880_1_1029 P i ec4604_2880_1_296 (ec4604_2880_1_956 P i) (ec4604_2880_1_987 P i) (ec4604_2880_1_1085 P i))) (ec4604_2880_1_1033 P i (ec4604_2880_1_941 P i) ec4604_2880_1_116 ec4604_2880_1_593 ec4604_2880_1_427 (ec4604_2880_1_1031 P i ec4604_2880_1_350 (ec4604_2880_1_941 P i) (ec4604_2880_1_1003 P i) (ec4604_2880_1_1076 P i)) (ec4604_2880_1_1121 P i)) (ec4604_2880_1_971 P i)))) (ec4604_2880_1_1135 P i genericMarker)

theorem ec4604_2880_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) ec4604_2880_1_874 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_868 ec4604_2880_1_874) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_868 ec4604_2880_1_874 Bool.true Bool.true (ec4604_2880_1_1149 P i genericMarker)

theorem ec4604_2880_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_842 ec4604_2880_1_850) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_842 ec4604_2880_1_850 Bool.false Bool.false (ec4604_2880_1_1064 P i ec4604_2880_1_785 ec4604_2880_1_762 Bool.false Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_781 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_375 P) (ec4604_2880_1_391 P) ec4604_2880_1_640 ec4604_2880_1_625 (ec4604_2880_1_1055 P i ec4604_2880_1_408 (ec4604_2880_1_375 P) (ec4604_2880_1_1050 P i) (ec4604_2880_1_1072 P i)) (ec4604_2880_1_1057 P i ec4604_2880_1_378 (ec4604_2880_1_391 P) (ec4604_2880_1_1012 P i) (ec4604_2880_1_1084 P i)) (ec4604_2880_1_379 P).2)) (ec4604_2880_1_1066 P i ec4604_2880_1_753 Bool.false (nat_lit 25599) (ec4604_2880_1_1061 P i (ec4604_2880_1_381 P) (ec4604_2880_1_294 P) ec4604_2880_1_531 ec4604_2880_1_627 (ec4604_2880_1_1055 P i ec4604_2880_1_202 (ec4604_2880_1_381 P) (ec4604_2880_1_725 P) (ec4604_2880_1_1124 P i)) (ec4604_2880_1_1057 P i ec4604_2880_1_384 (ec4604_2880_1_294 P) (ec4604_2880_1_1016 P i) (ec4604_2880_1_1079 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec4604_2880_1_282 P) (ec4604_2880_1_372 P) (ec4604_2880_1_165 P))))) (ec4604_2880_1_1145 P i)

theorem ec4604_2880_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_773 ec4604_2880_1_851) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_773 ec4604_2880_1_851 Bool.true Bool.true (ec4604_2880_1_1064 P i ec4604_2880_1_694 ec4604_2880_1_507 Bool.false Bool.true (ec4604_2880_1_1066 P i ec4604_2880_1_674 Bool.false (nat_lit 15103999) (ec4604_2880_1_1058 P i ec4604_2880_1_74 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_453 ec4604_2880_1_518 (ec4604_2880_1_1055 P i (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164999600)) (ec4604_2880_1_1132 P i)) (ec4604_2880_1_1126 P i) (ec4604_2880_1_17 P))) (ec4604_2880_1_1066 P i ec4604_2880_1_469 Bool.true (nat_lit 15026509) (ec4604_2880_1_1062 P i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_1054 P i)) (ec4604_2880_1_1133 P i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec4604_2880_1_1144 P i)

theorem ec4604_2880_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) ec4604_2880_1_871 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_863 ec4604_2880_1_871) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_863 ec4604_2880_1_871 Bool.true Bool.false (ec4604_2880_1_1154 P i)

theorem ec4604_2880_1_1156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_831 ec4604_2880_1_864) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_831 ec4604_2880_1_864 Bool.false Bool.false (ec4604_2880_1_1064 P i ec4604_2880_1_748 ec4604_2880_1_736 Bool.false Bool.false (ec4604_2880_1_1066 P i ec4604_2880_1_741 Bool.false (nat_lit 99) (ec4604_2880_1_1058 P i ec4604_2880_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec4604_2880_1_302) ec4604_2880_1_624 ec4604_2880_1_519 (ec4604_2880_1_1065 P i ec4604_2880_1_39 ec4604_2880_1_621 (nat_lit 256) (ec4604_2880_1_1055 P i ec4604_2880_1_367 ec4604_2880_1_39 (ec4604_2880_1_1010 P i) (ec4604_2880_1_1087 P i))) (ec4604_2880_1_1068 P i (nat_lit 595) (ec4604_2880_1_1129 P i)) ec4604_2880_1_219.2)) (ec4604_2880_1_1066 P i ec4604_2880_1_733 Bool.false (nat_lit 25599) (ec4604_2880_1_1058 P i (ec4604_2880_1_374 P) (ec4604_2880_1_112 P) ec4604_2880_1_576 ec4604_2880_1_553 (ec4604_2880_1_1055 P i ec4604_2880_1_290 (ec4604_2880_1_374 P) (ec4604_2880_1_982 P i) (ec4604_2880_1_1110 P i)) (ec4604_2880_1_1057 P i ec4604_2880_1_257 (ec4604_2880_1_112 P) (ec4604_2880_1_958 P i) (ec4604_2880_1_1120 P i)) (ec4604_2880_1_878 P)))) (ec4604_2880_1_1148 P i genericMarker)

theorem ec4604_2880_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) ec4604_2880_1_881 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_876 ec4604_2880_1_881) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_876 ec4604_2880_1_881 Bool.false Bool.true (ec4604_2880_1_1156 P i genericMarker)

theorem ec4604_2880_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_856 ec4604_2880_1_857) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1143 P i genericMarker (ec4604_2880_1_1146 P i)

theorem ec4604_2880_1_1161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) ec4604_2880_1_885 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_879 ec4604_2880_1_885) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1048 P i ec4604_2880_1_879 ec4604_2880_1_885 Bool.true Bool.true (ec4604_2880_1_1158 P i genericMarker)

theorem ec4604_2880_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_868 ec4604_2880_1_874) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1151 P i genericMarker (ec4604_2880_1_1139 P i genericMarker)

theorem ec4604_2880_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_863 ec4604_2880_1_871) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1155 P i (ec4604_2880_1_1153 P i)

theorem ec4604_2880_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) ec4604_2880_1_887 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_883 ec4604_2880_1_887) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_883 ec4604_2880_1_887 Bool.true Bool.true (ec4604_2880_1_1164 P i)

theorem ec4604_2880_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1028 P i) (Nat.add ec4604_2880_1_879 ec4604_2880_1_885) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1161 P i genericMarker (ec4604_2880_1_1163 P i genericMarker)

@[reducible] noncomputable def ec4604_4909_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_29

@[reducible] noncomputable def ec4604_4909_1_55 :
    Nat :=
  ec4604_4909_1_39 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_45

@[reducible] noncomputable def ec4604_4909_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_45

@[reducible] noncomputable def ec4604_4909_1_72 :
    Nat :=
  ec4604_4909_1_65 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_76 :
    Nat :=
  ec4604_4909_1_59 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_84 :
    Nat :=
  Nat.mul (nat_lit 70) ec4604_4909_1_55

@[reducible] noncomputable def ec4604_4909_1_87 :
    Nat :=
  ec4604_4909_1_39 ec4604_4909_1_10

@[reducible] noncomputable def ec4604_4909_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_74

@[reducible] noncomputable def ec4604_4909_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_74

@[reducible] noncomputable def ec4604_4909_1_97 :
    Nat :=
  ec4604_4909_1_65 ec4604_4909_1_0

@[reducible] noncomputable def ec4604_4909_1_98 :
    Nat :=
  Nat.mul (nat_lit 16) ec4604_4909_1_72

@[reducible] noncomputable def ec4604_4909_1_99 :
    Nat :=
  ec4604_4909_1_90 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_104 :
    Nat :=
  ec4604_4909_1_59 ec4604_4909_1_0

@[reducible] noncomputable def ec4604_4909_1_107 :
    Nat :=
  ec4604_4909_1_88 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_115 :
    Nat :=
  Nat.mul (nat_lit 16777216) ec4604_4909_1_107

@[reducible] noncomputable def ec4604_4909_1_116 :
    Nat :=
  Nat.mul (nat_lit 7) ec4604_4909_1_99

@[reducible] noncomputable def ec4604_4909_1_117 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_4909_1_99

@[reducible] noncomputable def ec4604_4909_1_118 :
    Nat :=
  ec4604_4909_1_59 ec4604_4909_1_23

@[reducible] noncomputable def ec4604_4909_1_120 :
    Nat :=
  ec4604_4909_1_88 ec4604_4909_1_15

@[reducible] noncomputable def ec4604_4909_1_121 :
    Nat :=
  ec4604_4909_1_90 ec4604_4909_1_15

@[reducible] noncomputable def ec4604_4909_1_122 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_97

@[reducible] noncomputable def ec4604_4909_1_125 :
    Nat :=
  Nat.add ec4604_4909_1_120 (nat_lit 0)

@[reducible] noncomputable def ec4604_4909_1_128 :
    Nat :=
  ec4604_4909_1_90 ec4604_4909_1_24

@[reducible] noncomputable def ec4604_4909_1_129 :
    Nat :=
  ec4604_4909_1_88 ec4604_4909_1_24

@[reducible] noncomputable def ec4604_4909_1_132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 167771711)) ec4604_4909_1_117

@[reducible] noncomputable def ec4604_4909_1_134 :
    Nat :=
  Nat.mul (nat_lit 64) ec4604_4909_1_128

@[reducible] noncomputable def ec4604_4909_1_137 :
    Nat :=
  ec4604_4909_1_90 ec4604_4909_1_51

@[reducible] noncomputable def ec4604_4909_1_138 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_4909_1_129

@[reducible] noncomputable def ec4604_4909_1_139 :
    Nat :=
  ec4604_4909_1_13 ec4604_4909_1_125

@[reducible] noncomputable def ec4604_4909_1_155 :
    Nat :=
  Nat.add ec4604_4909_1_98 ec4604_4909_1_104

@[reducible] noncomputable def ec4604_4909_1_162 :
    Nat :=
  ec4604_4909_1_12 ec4604_4909_1_155

@[reducible] noncomputable def ec4604_4909_1_170 :
    Nat :=
  Nat.add ec4604_4909_1_122 ec4604_4909_1_118

@[reducible] noncomputable def ec4604_4909_1_178 :
    Nat :=
  Nat.add ec4604_4909_1_138 ec4604_4909_1_116

@[reducible] noncomputable def ec4604_4909_1_184 :
    Nat :=
  Nat.add ec4604_4909_1_115 ec4604_4909_1_137

@[reducible] noncomputable def ec4604_4909_1_198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec4604_4909_1_178

@[reducible] noncomputable def ec4604_4909_1_199 :
    Nat :=
  ec4604_4909_1_13 ec4604_4909_1_184

theorem ec4604_4909_1_231 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211

theorem ec4604_4909_1_232 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211 ec4604_4909_1_29 ec4604_4909_1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211

theorem ec4604_4909_1_233 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211

theorem ec4604_4909_1_235 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_4909_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_4909_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4604_4909_1_230

theorem ec4604_4909_1_238 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_4909_1_230 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4604_4909_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4604_4909_1_230

@[reducible] noncomputable def ec4604_4909_1_253 :
    Nat :=
  Nat.add ec4604_4909_1_199 ec4604_4909_1_132

@[reducible] noncomputable def ec4604_4909_1_256 :
    Nat :=
  Nat.add ec4604_4909_1_139 ec4604_4909_1_198

theorem ec4604_4909_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_45 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)

theorem ec4604_4909_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)

theorem ec4604_4909_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_45 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)

theorem ec4604_4909_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) ec4604_4909_1_45 (ec4604_4909_1_312 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)

theorem ec4604_4909_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_4909_1_322 P e)

theorem ec4604_4909_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_322 P e) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_4909_1_322 P e)

theorem ec4604_4909_1_337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211 ec4604_4909_1_10 ec4604_4909_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211 ec4604_4909_1_10 ec4604_4909_1_146 ec4604_4909_1_93 ec4604_4909_1_232

theorem ec4604_4909_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) ec4604_4909_1_23 ec4604_4909_1_200 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_319 P e ec4604_4909_1_23 (ec4604_4909_1_259 P e) ec4604_4909_1_200 (ec4604_4909_1_323 P e)

theorem ec4604_4909_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) ec4604_4909_1_0 ec4604_4909_1_102 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_319 P e ec4604_4909_1_0 ec4604_4909_1_144 ec4604_4909_1_102 (ec4604_4909_1_368 P e)

theorem ec4604_4909_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) ec4604_4909_1_0 ec4604_4909_1_102 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_373 P e

theorem ec4604_4909_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) ec4604_4909_1_23 ec4604_4909_1_200 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_368 P e

theorem ec4604_4909_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_324 P e

theorem ec4604_4909_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_45 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_321 P e

theorem ec4604_4909_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_322 P e) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_322 P e) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_325 P e

theorem ec4604_4909_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) ec4604_4909_1_45 (ec4604_4909_1_312 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_323 P e

theorem ec4604_4909_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_45 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_318 P e

theorem ec4604_4909_1_429 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 671091280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 671091280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_74 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)

theorem ec4604_4909_1_430 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) ec4604_4909_1_74 (ec4604_4909_1_427 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)

theorem ec4604_4909_1_431 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 671091280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 671091280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)

theorem ec4604_4909_1_433 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 671091280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 671091280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_74 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)

theorem ec4604_4909_1_434 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_432 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_432 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_4909_1_432 i)

theorem ec4604_4909_1_435 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_432 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_432 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_432 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_4909_1_432 i)

theorem ec4604_4909_1_437 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_432 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_432 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_4909_1_432 i)

theorem ec4604_4909_1_438 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_432 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_432 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_4909_1_432 i)

theorem ec4604_4909_1_439 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_432 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_432 i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_432 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_4909_1_432 i)

theorem ec4604_4909_1_459 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) ec4604_4909_1_51 ec4604_4909_1_255 :=
  fun (i : Nat) ↦ ec4604_4909_1_431 i ec4604_4909_1_51 (ec4604_4909_1_414 i) ec4604_4909_1_255 (ec4604_4909_1_430 i)

theorem ec4604_4909_1_469 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) ec4604_4909_1_24 ec4604_4909_1_158 :=
  fun (i : Nat) ↦ ec4604_4909_1_431 i ec4604_4909_1_24 ec4604_4909_1_146 ec4604_4909_1_158 (ec4604_4909_1_459 i)

theorem ec4604_4909_1_480 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) ec4604_4909_1_15 ec4604_4909_1_108 :=
  fun (i : Nat) ↦ ec4604_4909_1_431 i ec4604_4909_1_15 ec4604_4909_1_64 ec4604_4909_1_108 (ec4604_4909_1_469 i)

theorem ec4604_4909_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_502 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)) ec4604_4909_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_74 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec4604_4909_1_429 i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 671091280)) (ec4604_4909_1_480 i)

theorem ec4604_4909_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), Not (@LE.le.{0} Real Real.instLE (ec4604_4909_1_406 e i) (ec4604_4909_1_410 P i)) → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_566 P i) (ec4604_4909_1_570 e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_4909_1_406 e i) (ec4604_4909_1_410 P i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec4604_4909_1_570 e i) (ec4604_4909_1_566 P i) h

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end


