-- Prove2me | Definitions.hex_39.hex_59.Def_OAIQ844VE213
-- name    : OAIQ844VE213
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:46:52.00001+00:00
-- url     : https://prove2.me/theorems/3959dbd4-ac4b-597a-aefa-246fdd5481c4
-- title:
--   Definitions bundle OAIQ844VE213 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 137 declarations of OpenAI's Lean: 61 definitions and 76 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_232`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_259`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_2064_1_272` and 21 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE194`, `OAIQ844VE197` and `OAIQ844VE199` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE257`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_de.hex_5d.Def_OAIQ844VE194
import Definitions.hex_75.hex_ea.Def_OAIQ844VE197
import Definitions.hex_53.hex_ec.Def_OAIQ844VE199

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

lemma rate_le (a : Bool) : g.rate a ≤ g.C := by
  cases a
  · refine le_trans ?_ g.hd'
    rw [← g.low_plus, rate]
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left g.margin_pos.le (by norm_num)
  · exact le_rfl

@[reducible] noncomputable def ec96553_2064_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_32

@[reducible] noncomputable def ec96553_2064_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_32

@[reducible] noncomputable def ec96553_2064_1_60 :
    Nat :=
  ec96553_2064_1_48 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_69 :
    Nat :=
  ec96553_2064_1_49 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_58

@[reducible] noncomputable def ec96553_2064_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_70

@[reducible] noncomputable def ec96553_2064_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_58

@[reducible] noncomputable def ec96553_2064_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_70

@[reducible] noncomputable def ec96553_2064_1_99 :
    Nat :=
  ec96553_2064_1_48 ec96553_2064_1_7

@[reducible] noncomputable def ec96553_2064_1_105 :
    Nat :=
  ec96553_2064_1_82 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_106 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec96553_2064_1_69

theorem ec96553_2064_1_109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec96553_2064_1_59

theorem ec96553_2064_1_111 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec96553_2064_1_59

@[reducible] noncomputable def ec96553_2064_1_113 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_2064_1_60

@[reducible] noncomputable def ec96553_2064_1_116 :
    Nat :=
  ec96553_2064_1_90 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_119 :
    Nat :=
  ec96553_2064_1_91 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_128 :
    Nat :=
  ec96553_2064_1_74 (nat_lit 1)

theorem ec96553_2064_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_2064_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec96553_2064_1_59

@[reducible] noncomputable def ec96553_2064_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_112

@[reducible] noncomputable def ec96553_2064_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_112

@[reducible] noncomputable def ec96553_2064_1_139 :
    Nat :=
  ec96553_2064_1_82 ec96553_2064_1_3

@[reducible] noncomputable def ec96553_2064_1_140 :
    Nat :=
  ec96553_2064_1_91 ec96553_2064_1_3

@[reducible] noncomputable def ec96553_2064_1_149 :
    Nat :=
  ec96553_2064_1_74 ec96553_2064_1_17

@[reducible] noncomputable def ec96553_2064_1_151 :
    Nat :=
  ec96553_2064_1_132 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_157 :
    Nat :=
  ec96553_2064_1_131 (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_158 :
    Nat :=
  Nat.mul (nat_lit 297) ec96553_2064_1_119

@[reducible] noncomputable def ec96553_2064_1_165 :
    Nat :=
  ec96553_2064_1_90 ec96553_2064_1_17

@[reducible] noncomputable def ec96553_2064_1_181 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec96553_2064_1_113

@[reducible] noncomputable def ec96553_2064_1_188 :
    Nat :=
  ec96553_2064_1_90 ec96553_2064_1_36

@[reducible] noncomputable def ec96553_2064_1_190 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_2064_1_148

@[reducible] noncomputable def ec96553_2064_1_191 :
    Nat :=
  ec96553_2064_1_82 ec96553_2064_1_30

@[reducible] noncomputable def ec96553_2064_1_193 :
    Nat :=
  ec96553_2064_1_74 ec96553_2064_1_36

@[reducible] noncomputable def ec96553_2064_1_195 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_2064_1_165

@[reducible] noncomputable def ec96553_2064_1_201 :
    Nat :=
  ec96553_2064_1_132 ec96553_2064_1_15

@[reducible] noncomputable def ec96553_2064_1_205 :
    Nat :=
  ec96553_2064_1_131 ec96553_2064_1_15

@[reducible] noncomputable def ec96553_2064_1_209 :
    Nat :=
  ec96553_2064_1_91 ec96553_2064_1_30

@[reducible] noncomputable def ec96553_2064_1_211 :
    Nat :=
  Nat.mul (nat_lit 1485) ec96553_2064_1_157

@[reducible] noncomputable def ec96553_2064_1_218 :
    Nat :=
  ec96553_2064_1_131 ec96553_2064_1_29

@[reducible] noncomputable def ec96553_2064_1_219 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_2064_1_193

@[reducible] noncomputable def ec96553_2064_1_225 :
    Nat :=
  Nat.mul (nat_lit 128) ec96553_2064_1_191

@[reducible] noncomputable def ec96553_2064_1_227 :
    Nat :=
  ec96553_2064_1_132 ec96553_2064_1_29

@[reducible] noncomputable def ec96553_2064_1_230 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_2064_1_209

@[reducible] noncomputable def ec96553_2064_1_232 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_2064_1_218

@[reducible] noncomputable def ec96553_2064_1_235 :
    Nat :=
  ec96553_2064_1_131 ec96553_2064_1_61

@[reducible] noncomputable def ec96553_2064_1_236 :
    Nat :=
  ec96553_2064_1_132 ec96553_2064_1_61

@[reducible] noncomputable def ec96553_2064_1_241 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_2064_1_236

@[reducible] noncomputable def ec96553_2064_1_243 :
    Nat :=
  Nat.add ec96553_2064_1_106 ec96553_2064_1_99

@[reducible] noncomputable def ec96553_2064_1_254 :
    Nat :=
  Nat.add ec96553_2064_1_116 ec96553_2064_1_149

@[reducible] noncomputable def ec96553_2064_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec96553_2064_1_254

@[reducible] noncomputable def ec96553_2064_1_262 :
    Nat :=
  Nat.add ec96553_2064_1_147 ec96553_2064_1_207

@[reducible] noncomputable def ec96553_2064_1_266 :
    Nat :=
  ec96553_2064_1_180 ec96553_2064_1_190

@[reducible] noncomputable def ec96553_2064_1_272 :
    Nat :=
  Nat.add ec96553_2064_1_230 ec96553_2064_1_139

@[reducible] noncomputable def ec96553_2064_1_275 :
    Nat :=
  Nat.add ec96553_2064_1_157 ec96553_2064_1_227

@[reducible] noncomputable def ec96553_2064_1_280 :
    Nat :=
  Nat.add ec96553_2064_1_158 ec96553_2064_1_225

@[reducible] noncomputable def ec96553_2064_1_288 :
    Nat :=
  ec96553_2064_1_9 ec96553_2064_1_262

@[reducible] noncomputable def ec96553_2064_1_293 :
    Nat :=
  Nat.add ec96553_2064_1_195 ec96553_2064_1_219

@[reducible] noncomputable def ec96553_2064_1_294 :
    Nat :=
  ec96553_2064_1_12 ec96553_2064_1_272

@[reducible] noncomputable def ec96553_2064_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec96553_2064_1_280

@[reducible] noncomputable def ec96553_2064_1_301 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec96553_2064_1_275

@[reducible] noncomputable def ec96553_2064_1_308 :
    Nat :=
  Nat.add ec96553_2064_1_211 ec96553_2064_1_241

@[reducible] noncomputable def ec96553_2064_1_313 :
    Nat :=
  Nat.add ec96553_2064_1_232 ec96553_2064_1_235

theorem ec96553_2064_1_329 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303

theorem ec96553_2064_1_331 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303

theorem ec96553_2064_1_332 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 ec96553_2064_1_70 ec96553_2064_1_303 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303

theorem ec96553_2064_1_336 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303

theorem ec96553_2064_1_341 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_337 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_337

theorem ec96553_2064_1_347 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_337 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_337 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_337

theorem ec96553_2064_1_348 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_337

@[reducible] noncomputable def ec96553_2064_1_358 :
    Nat :=
  Nat.add ec96553_2064_1_313 ec96553_2064_1_201

@[reducible] noncomputable def ec96553_2064_1_363 :
    Nat :=
  ec96553_2064_1_9 ec96553_2064_1_358

theorem ec96553_2064_1_373 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352

theorem ec96553_2064_1_374 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 ec96553_2064_1_112 ec96553_2064_1_352 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352

theorem ec96553_2064_1_376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352

theorem ec96553_2064_1_380 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352

theorem ec96553_2064_1_382 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_377 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_377 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_377

theorem ec96553_2064_1_383 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_377 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_377

theorem ec96553_2064_1_384 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_377

theorem ec96553_2064_1_387 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_377 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_377 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_377 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_377

theorem ec96553_2064_1_389 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_377 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_377 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_377

theorem ec96553_2064_1_392 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355

theorem ec96553_2064_1_399 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355

theorem ec96553_2064_1_402 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355

theorem ec96553_2064_1_403 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 ec96553_2064_1_58 ec96553_2064_1_355 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355

theorem ec96553_2064_1_411 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_400

theorem ec96553_2064_1_413 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_400 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_400 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_400

theorem ec96553_2064_1_414 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_400 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_400

theorem ec96553_2064_1_421 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364

theorem ec96553_2064_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364

theorem ec96553_2064_1_424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364 ec96553_2064_1_32 ec96553_2064_1_364 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364

theorem ec96553_2064_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g) ec96553_2064_1_59 (ec96553_2064_1_430 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_126 (ec96553_2064_1_430 g)

theorem ec96553_2064_1_442 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_59 d) :=
  ec96553_2064_1_109 ec96553_2064_1_431

theorem ec96553_2064_1_443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_59 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_109 (ec96553_2064_1_430 g)

theorem ec96553_2064_1_444 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431 d t :=
  ec96553_2064_1_130 ec96553_2064_1_431

theorem ec96553_2064_1_445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_130 (ec96553_2064_1_430 g)

theorem ec96553_2064_1_446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_59 d) :=
  ec96553_2064_1_111 ec96553_2064_1_431

theorem ec96553_2064_1_448 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431 ec96553_2064_1_59 ec96553_2064_1_431 :=
  ec96553_2064_1_126 ec96553_2064_1_431

theorem ec96553_2064_1_449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_2064_1_59 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_111 (ec96553_2064_1_430 g)

theorem ec96553_2064_1_450 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_441

theorem ec96553_2064_1_451 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_441 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_2064_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_441

theorem ec96553_2064_1_452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_447 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_447 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_447 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_2064_1_447 g)

theorem ec96553_2064_1_453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_447 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_447 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_2064_1_447 g)

theorem ec96553_2064_1_454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_447 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_2064_1_447 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_2064_1_447 g)

@[reducible] noncomputable def ec96553_2064_1_456 :
    Nat :=
  Nat.add ec96553_2064_1_308 ec96553_2064_1_363

theorem ec96553_2064_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 ec96553_2064_1_30 ec96553_2064_1_248 :=
  ec96553_2064_1_336 ec96553_2064_1_30 ec96553_2064_1_21 ec96553_2064_1_248 ec96553_2064_1_332

theorem ec96553_2064_1_494 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 ec96553_2064_1_61 ec96553_2064_1_305 :=
  ec96553_2064_1_376 ec96553_2064_1_61 ec96553_2064_1_23 ec96553_2064_1_305 ec96553_2064_1_374

theorem ec96553_2064_1_496 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 ec96553_2064_1_36 ec96553_2064_1_318 :=
  ec96553_2064_1_392 ec96553_2064_1_36 ec96553_2064_1_21 ec96553_2064_1_318 ec96553_2064_1_403

theorem ec96553_2064_1_500 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 ec96553_2064_1_3 ec96553_2064_1_154 :=
  ec96553_2064_1_336 ec96553_2064_1_3 ec96553_2064_1_23 ec96553_2064_1_154 ec96553_2064_1_469

theorem ec96553_2064_1_503 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364 ec96553_2064_1_7 ec96553_2064_1_161 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364 ec96553_2064_1_7 ec96553_2064_1_314 ec96553_2064_1_161 ec96553_2064_1_424

theorem ec96553_2064_1_505 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431 ec96553_2064_1_41 ec96553_2064_1_250 :=
  ec96553_2064_1_444 ec96553_2064_1_41 ec96553_2064_1_320 ec96553_2064_1_250 ec96553_2064_1_448

theorem ec96553_2064_1_506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g) ec96553_2064_1_41 (ec96553_2064_1_245 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_445 g ec96553_2064_1_41 ec96553_2064_1_320 (ec96553_2064_1_245 g) (ec96553_2064_1_438 g)

theorem ec96553_2064_1_507 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 ec96553_2064_1_29 ec96553_2064_1_246 :=
  ec96553_2064_1_376 ec96553_2064_1_29 ec96553_2064_1_18 ec96553_2064_1_246 ec96553_2064_1_494

theorem ec96553_2064_1_511 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 ec96553_2064_1_17 ec96553_2064_1_168 :=
  ec96553_2064_1_392 ec96553_2064_1_17 ec96553_2064_1_253 ec96553_2064_1_168 ec96553_2064_1_496

theorem ec96553_2064_1_513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 (ec96553_2064_1_430 g) ec96553_2064_1_14 ec96553_2064_1_153 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_445 g ec96553_2064_1_14 (ec96553_2064_1_24 g) ec96553_2064_1_153 (ec96553_2064_1_506 g)

theorem ec96553_2064_1_514 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_2064_1_59 ec96553_2064_1_431 ec96553_2064_1_14 ec96553_2064_1_153 :=
  ec96553_2064_1_444 ec96553_2064_1_14 ec96553_2064_1_20 ec96553_2064_1_153 ec96553_2064_1_505

theorem ec96553_2064_1_516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 ec96553_2064_1_15 ec96553_2064_1_171 :=
  ec96553_2064_1_376 ec96553_2064_1_15 ec96553_2064_1_20 ec96553_2064_1_171 ec96553_2064_1_507

theorem ec96553_2064_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_2064_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_2064_1_112 (nat_lit 1)) :=
  ec96553_2064_1_373 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec96553_2064_1_516

theorem ec96553_2064_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_2064_1_441 (Nat.add ec96553_2064_1_266 ec96553_2064_1_288) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_441 ec96553_2064_1_266 ec96553_2064_1_288 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_441 ec96553_2064_1_92 ec96553_2064_1_45 ec96553_2064_1_175 ec96553_2064_1_190 (ec96553_2064_1_450 ec96553_2064_1_54 ec96553_2064_1_102 (nat_lit 2125) (ec96553_2064_1_442 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec96553_2064_1_514)) (ec96553_2064_1_451 ec96553_2064_1_20 ec96553_2064_1_148 (nat_lit 64) (ec96553_2064_1_446 ec96553_2064_1_14 ec96553_2064_1_20 ec96553_2064_1_153 ec96553_2064_1_505)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec96553_2064_1_112 ec96553_2064_1_352 (Nat.add ec96553_2064_1_301 ec96553_2064_1_456) ec96553_2064_1_92 ec96553_2064_1_45 (Nat.mul (nat_lit 2125) ec96553_2064_1_151) (Nat.mul (nat_lit 64) ec96553_2064_1_205) (ec96553_2064_1_383 ec96553_2064_1_54 ec96553_2064_1_151 (nat_lit 2125) (ec96553_2064_1_380 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec96553_2064_1_516)) (ec96553_2064_1_384 ec96553_2064_1_20 ec96553_2064_1_205 (nat_lit 64) (ec96553_2064_1_373 ec96553_2064_1_15 ec96553_2064_1_20 ec96553_2064_1_171 ec96553_2064_1_507)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_2064_1_387 ec96553_2064_1_301 ec96553_2064_1_456 Bool.false Bool.false (ec96553_2064_1_382 ec96553_2064_1_275 Bool.false (nat_lit 639) (ec96553_2064_1_389 ec96553_2064_1_54 ec96553_2064_1_18 ec96553_2064_1_157 ec96553_2064_1_227 ec96553_2064_1_521 (ec96553_2064_1_380 ec96553_2064_1_29 ec96553_2064_1_18 ec96553_2064_1_246 ec96553_2064_1_494) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec96553_2064_1_54 ec96553_2064_1_253 ec96553_2064_1_18 ec96553_2064_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_2064_1_18 ec96553_2064_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec96553_2064_1_387 ec96553_2064_1_308 ec96553_2064_1_363 Bool.false Bool.false (ec96553_2064_1_389 ec96553_2064_1_77 ec96553_2064_1_46 ec96553_2064_1_211 ec96553_2064_1_241 (ec96553_2064_1_384 ec96553_2064_1_54 ec96553_2064_1_157 (nat_lit 1485) ec96553_2064_1_521) (ec96553_2064_1_383 ec96553_2064_1_23 ec96553_2064_1_236 (nat_lit 64) (ec96553_2064_1_380 ec96553_2064_1_61 ec96553_2064_1_23 ec96553_2064_1_305 ec96553_2064_1_374)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec96553_2064_1_70 ec96553_2064_1_303 (Nat.add ec96553_2064_1_300 ec96553_2064_1_294) ec96553_2064_1_77 ec96553_2064_1_46 (Nat.mul (nat_lit 1485) ec96553_2064_1_105) (Nat.mul (nat_lit 64) ec96553_2064_1_140) (ec96553_2064_1_341 ec96553_2064_1_54 ec96553_2064_1_105 (nat_lit 1485) (ec96553_2064_1_331 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec96553_2064_1_500)) (ec96553_2064_1_348 ec96553_2064_1_23 ec96553_2064_1_140 (nat_lit 64) (ec96553_2064_1_329 ec96553_2064_1_3 ec96553_2064_1_23 ec96553_2064_1_154 ec96553_2064_1_469)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_337 ec96553_2064_1_300 ec96553_2064_1_294 Bool.false Bool.false (ec96553_2064_1_347 ec96553_2064_1_280 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_2064_1_337 ec96553_2064_1_85 ec96553_2064_1_52 ec96553_2064_1_158 ec96553_2064_1_225 (ec96553_2064_1_348 ec96553_2064_1_54 ec96553_2064_1_119 (nat_lit 297) (ec96553_2064_1_329 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec96553_2064_1_500)) (ec96553_2064_1_341 ec96553_2064_1_21 ec96553_2064_1_191 (nat_lit 128) (ec96553_2064_1_331 ec96553_2064_1_30 ec96553_2064_1_21 ec96553_2064_1_248 ec96553_2064_1_332)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec96553_2064_1_58 ec96553_2064_1_355 (Nat.add ec96553_2064_1_259 ec96553_2064_1_293) ec96553_2064_1_85 ec96553_2064_1_52 (Nat.mul (nat_lit 297) ec96553_2064_1_128) (Nat.mul (nat_lit 128) ec96553_2064_1_188) (ec96553_2064_1_414 ec96553_2064_1_54 ec96553_2064_1_128 (nat_lit 297) (ec96553_2064_1_402 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec96553_2064_1_511)) (ec96553_2064_1_411 ec96553_2064_1_21 ec96553_2064_1_188 (nat_lit 128) (ec96553_2064_1_399 ec96553_2064_1_36 ec96553_2064_1_21 ec96553_2064_1_318 ec96553_2064_1_403)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_400 ec96553_2064_1_259 ec96553_2064_1_293 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_400 ec96553_2064_1_254 Bool.false (nat_lit 593) (ec96553_2064_1_413 ec96553_2064_1_54 ec96553_2064_1_253 ec96553_2064_1_116 ec96553_2064_1_149 (ec96553_2064_1_399 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec96553_2064_1_511) (ec96553_2064_1_402 ec96553_2064_1_17 ec96553_2064_1_253 ec96553_2064_1_168 ec96553_2064_1_496) ec96553_2064_1_427)) (ec96553_2064_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_2064_1_253) ec96553_2064_1_57 ec96553_2064_1_195 ec96553_2064_1_219 (ec96553_2064_1_411 ec96553_2064_1_253 ec96553_2064_1_165 (nat_lit 594) (ec96553_2064_1_399 ec96553_2064_1_17 ec96553_2064_1_253 ec96553_2064_1_168 ec96553_2064_1_496)) (ec96553_2064_1_414 ec96553_2064_1_21 ec96553_2064_1_193 (nat_lit 256) (ec96553_2064_1_402 ec96553_2064_1_36 ec96553_2064_1_21 ec96553_2064_1_318 ec96553_2064_1_403)) ec96553_2064_1_182.1))))) (ec96553_2064_1_347 ec96553_2064_1_272 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_2064_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_2064_1_21) ec96553_2064_1_23 ec96553_2064_1_230 ec96553_2064_1_139 (ec96553_2064_1_348 ec96553_2064_1_21 ec96553_2064_1_209 (nat_lit 10) (ec96553_2064_1_329 ec96553_2064_1_30 ec96553_2064_1_21 ec96553_2064_1_248 ec96553_2064_1_332)) (ec96553_2064_1_331 ec96553_2064_1_3 ec96553_2064_1_23 ec96553_2064_1_154 ec96553_2064_1_469) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))))) (ec96553_2064_1_382 ec96553_2064_1_358 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_2064_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_2064_1_51 ec96553_2064_1_23) ec96553_2064_1_20 ec96553_2064_1_313 ec96553_2064_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec96553_2064_1_377 ec96553_2064_1_51 ec96553_2064_1_23 ec96553_2064_1_232 ec96553_2064_1_235 (ec96553_2064_1_384 ec96553_2064_1_18 ec96553_2064_1_218 (nat_lit 10) (ec96553_2064_1_373 ec96553_2064_1_29 ec96553_2064_1_18 ec96553_2064_1_246 ec96553_2064_1_494)) (ec96553_2064_1_373 ec96553_2064_1_61 ec96553_2064_1_23 ec96553_2064_1_305 ec96553_2064_1_374)) (ec96553_2064_1_380 ec96553_2064_1_15 ec96553_2064_1_20 ec96553_2064_1_171 ec96553_2064_1_507) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_441 ec96553_2064_1_262 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_2064_1_441 ec96553_2064_1_20 ec96553_2064_1_320 ec96553_2064_1_147 ec96553_2064_1_207 (ec96553_2064_1_442 ec96553_2064_1_14 ec96553_2064_1_20 ec96553_2064_1_153 ec96553_2064_1_505) (ec96553_2064_1_446 ec96553_2064_1_41 ec96553_2064_1_320 ec96553_2064_1_250 ec96553_2064_1_448) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec96553_2064_1_314 Bool.false (nat_lit 10000000000) (nat_lit 1) ec96553_2064_1_290)))

theorem ec96553_2064_1_532 :
    @LE.le.{0} Real Real.instLE ec96553_2064_1_92 ec96553_2064_1_328 :=
  ec96553_2064_1_127 ec96553_2064_1_431 (Nat.add ec96553_2064_1_266 ec96553_2064_1_288) ec96553_2064_1_92 ec96553_2064_1_328 ec96553_2064_1_146 (Nat.mul (nat_lit 64) ec96553_2064_1_200) (ec96553_2064_1_451 ec96553_2064_1_54 ec96553_2064_1_118 (nat_lit 2125) (ec96553_2064_1_446 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec96553_2064_1_514)) (ec96553_2064_1_450 ec96553_2064_1_320 ec96553_2064_1_200 (nat_lit 64) (ec96553_2064_1_442 ec96553_2064_1_41 ec96553_2064_1_320 ec96553_2064_1_250 ec96553_2064_1_448)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec96553_2064_1_529

theorem ec96553_2064_1_534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_447 g) (Nat.add ec96553_2064_1_175 ec96553_2064_1_220) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_452 g ec96553_2064_1_92 ec96553_2064_1_328 ec96553_2064_1_175 ec96553_2064_1_220 (ec96553_2064_1_454 g ec96553_2064_1_54 ec96553_2064_1_102 (nat_lit 2125) (ec96553_2064_1_443 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec96553_2064_1_513 g))) (ec96553_2064_1_453 g ec96553_2064_1_320 ec96553_2064_1_207 (nat_lit 64) (ec96553_2064_1_449 g ec96553_2064_1_41 ec96553_2064_1_320 (ec96553_2064_1_245 g) (ec96553_2064_1_438 g))) ec96553_2064_1_532

theorem ec96553_2064_1_535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_447 g) ec96553_2064_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_447 g) (Nat.add ec96553_2064_1_278 ec96553_2064_1_287) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_2064_1_447 g) ec96553_2064_1_278 ec96553_2064_1_287 Bool.false Bool.false (ec96553_2064_1_534 g)

theorem ec96553_2064_1_537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_447 g) (Nat.add ec96553_2064_1_278 ec96553_2064_1_287) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_535 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_2064_1_447 g) ec96553_2064_1_268 Bool.false (nat_lit 63) (ec96553_2064_1_452 g ec96553_2064_1_320 (ec96553_2064_1_24 g) ec96553_2064_1_200 ec96553_2064_1_148 (ec96553_2064_1_443 g ec96553_2064_1_41 ec96553_2064_1_320 (ec96553_2064_1_245 g) (ec96553_2064_1_438 g)) (ec96553_2064_1_449 g ec96553_2064_1_14 (ec96553_2064_1_24 g) ec96553_2064_1_153 (ec96553_2064_1_506 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec96553_2064_1_314 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec96553_2064_1_32 ec96553_2064_1_364 (Nat.add ec96553_2064_1_181 ec96553_2064_1_243) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_2064_1_314 (nat_lit 0) (ec96553_2064_1_49 ec96553_2064_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec96553_2064_1_422) (ec96553_2064_1_421 ec96553_2064_1_7 ec96553_2064_1_314 ec96553_2064_1_161 ec96553_2064_1_424) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_422 ec96553_2064_1_181 ec96553_2064_1_243 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_2064_1_422 ec96553_2064_1_113 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec96553_2064_1_422 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_2064_1_54 (nat_lit 0) ec96553_2064_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec96553_2064_1_422) (ec96553_2064_1_423 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec96553_2064_1_503) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_2064_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec96553_2064_1_54) ec96553_2064_1_314 ec96553_2064_1_106 ec96553_2064_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_2064_1_422 ec96553_2064_1_54 ec96553_2064_1_69 (nat_lit 10000000000) (ec96553_2064_1_421 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec96553_2064_1_503)) (ec96553_2064_1_423 ec96553_2064_1_7 ec96553_2064_1_314 ec96553_2064_1_161 ec96553_2064_1_424) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec96553_2064_1_314 ec96553_2064_1_54 Bool.false (nat_lit 10000000000) (nat_lit 0) ec96553_2064_1_290)))))))

theorem ec96553_2064_1_540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec96553_2064_1_92 (ec96553_2064_1_55 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_127 (ec96553_2064_1_430 g) (Nat.add ec96553_2064_1_278 ec96553_2064_1_287) ec96553_2064_1_92 (ec96553_2064_1_55 g) ec96553_2064_1_146 (Nat.mul (nat_lit 64) ec96553_2064_1_147) (ec96553_2064_1_453 g ec96553_2064_1_54 ec96553_2064_1_118 (nat_lit 2125) (ec96553_2064_1_449 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec96553_2064_1_513 g))) (ec96553_2064_1_454 g (ec96553_2064_1_24 g) ec96553_2064_1_147 (nat_lit 64) (ec96553_2064_1_443 g ec96553_2064_1_14 (ec96553_2064_1_24 g) ec96553_2064_1_153 (ec96553_2064_1_506 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_2064_1_537 g)

theorem ec96553_2064_1_541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_396 g) (Nat.add ec96553_2064_1_163 ec96553_2064_1_229) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_2064_1_396 g) ec96553_2064_1_92 (ec96553_2064_1_55 g) ec96553_2064_1_163 ec96553_2064_1_229 (ec96553_2064_1_418 g ec96553_2064_1_54 ec96553_2064_1_98 (nat_lit 2125) (ec96553_2064_1_394 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35280)) (ec96553_2064_1_509 g))) (ec96553_2064_1_416 g (ec96553_2064_1_24 g) ec96553_2064_1_187 (nat_lit 64) (ec96553_2064_1_398 g ec96553_2064_1_31 (ec96553_2064_1_24 g) (ec96553_2064_1_316 g) (ec96553_2064_1_395 g))) (ec96553_2064_1_540 g)

theorem ec96553_2064_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_396 g) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_2064_1_276) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_412 g ec96553_2064_1_276 Bool.false (nat_lit 3) (ec96553_2064_1_541 g)

theorem ec96553_2064_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_396 g) ec96553_2064_1_299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_396 g) (Nat.add ec96553_2064_1_297 ec96553_2064_1_299) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_2064_1_396 g) ec96553_2064_1_297 ec96553_2064_1_299 Bool.false Bool.false (ec96553_2064_1_542 g)

theorem ec96553_2064_1_544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_396 g) (Nat.add ec96553_2064_1_297 ec96553_2064_1_299) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_543 g (ec96553_2064_1_412 g ec96553_2064_1_279 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_2064_1_396 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec96553_2064_1_24 g)) (ec96553_2064_1_252 g) ec96553_2064_1_228 ec96553_2064_1_164 (ec96553_2064_1_418 g (ec96553_2064_1_24 g) ec96553_2064_1_197 (nat_lit 4) (ec96553_2064_1_394 g ec96553_2064_1_31 (ec96553_2064_1_24 g) (ec96553_2064_1_316 g) (ec96553_2064_1_395 g))) (ec96553_2064_1_398 g ec96553_2064_1_11 (ec96553_2064_1_252 g) ec96553_2064_1_142 (ec96553_2064_1_497 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_2064_1_38 (@Eq.refl.{1} Bool Bool.true)).2.2.1))

theorem ec96553_2064_1_545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec96553_2064_1_92 (ec96553_2064_1_256 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 35280) ec96553_2064_1_72 (ec96553_2064_1_357 g) (Nat.add ec96553_2064_1_297 ec96553_2064_1_299) ec96553_2064_1_92 (ec96553_2064_1_256 g) (Nat.mul (nat_lit 2125) ec96553_2064_1_104) (Nat.mul (nat_lit 16) ec96553_2064_1_137) (ec96553_2064_1_416 g ec96553_2064_1_54 ec96553_2064_1_104 (nat_lit 2125) (ec96553_2064_1_398 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35280)) (ec96553_2064_1_509 g))) (ec96553_2064_1_418 g (ec96553_2064_1_252 g) ec96553_2064_1_137 (nat_lit 16) (ec96553_2064_1_394 g ec96553_2064_1_11 (ec96553_2064_1_252 g) ec96553_2064_1_142 (ec96553_2064_1_497 g))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_2064_1_544 g)

theorem ec96553_2064_1_546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) (Nat.add ec96553_2064_1_141 ec96553_2064_1_216) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_2064_1_461 g) ec96553_2064_1_92 (ec96553_2064_1_256 g) ec96553_2064_1_141 ec96553_2064_1_216 (ec96553_2064_1_467 g ec96553_2064_1_54 ec96553_2064_1_125 (nat_lit 2125) (ec96553_2064_1_459 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3296768)) (ec96553_2064_1_523 g))) (ec96553_2064_1_466 g (ec96553_2064_1_252 g) ec96553_2064_1_194 (nat_lit 16) (ec96553_2064_1_458 g ec96553_2064_1_34 (ec96553_2064_1_252 g) (ec96553_2064_1_368 g) (ec96553_2064_1_462 g))) (ec96553_2064_1_545 g)

theorem ec96553_2064_1_547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) (Nat.mul (Nat.succ (nat_lit 383)) ec96553_2064_1_281) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_465 g ec96553_2064_1_281 Bool.false (nat_lit 383) (ec96553_2064_1_546 g)

theorem ec96553_2064_1_548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) ec96553_2064_1_289 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_2064_1_461 g) (Nat.add ec96553_2064_1_295 ec96553_2064_1_289) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_2064_1_463 g ec96553_2064_1_295 ec96553_2064_1_289 Bool.false Bool.true (ec96553_2064_1_547 g)

theorem ec96553_2064_1_549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec96553_2064_1_360 g) ec96553_2064_1_311) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_2064_1_360 g) ec96553_2064_1_311)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3296768) ec96553_2064_1_68 (ec96553_2064_1_455 g) (Nat.add ec96553_2064_1_425 ec96553_2064_1_353) (ec96553_2064_1_463 g ec96553_2064_1_425 ec96553_2064_1_353 Bool.true Bool.true (ec96553_2064_1_548 g (ec96553_2064_1_465 g ec96553_2064_1_267 Bool.true (nat_lit 15) (ec96553_2064_1_464 g (ec96553_2064_1_340 g) ec96553_2064_1_78 ec96553_2064_1_210 ec96553_2064_1_144 (ec96553_2064_1_467 g (ec96553_2064_1_321 g) ec96553_2064_1_160 (nat_lit 128) (ec96553_2064_1_459 g ec96553_2064_1_16 (ec96553_2064_1_321 g) ec96553_2064_1_150 (ec96553_2064_1_512 g))) (ec96553_2064_1_466 g ec96553_2064_1_54 ec96553_2064_1_123 (nat_lit 851) (ec96553_2064_1_525 g)) (ec96553_2064_1_114 (ec96553_2064_1_468 g) (ec96553_2064_1_270 ec96553_2064_1_285) (ec96553_2064_1_340 g) ec96553_2064_1_78 ec96553_2064_1_221 ec96553_2064_1_135 (ec96553_2064_1_477 g (ec96553_2064_1_321 g) ec96553_2064_1_199 (nat_lit 128) (ec96553_2064_1_476 g ec96553_2064_1_35 (ec96553_2064_1_321 g) (ec96553_2064_1_401 g) (ec96553_2064_1_474 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_2064_1_475 g) ec96553_2064_1_54 ec96553_2064_1_101 (nat_lit 851) (ec96553_2064_1_473 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) (ec96553_2064_1_524 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_2064_1_475 g) ec96553_2064_1_263 ec96553_2064_1_285 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_2064_1_475 g) ec96553_2064_1_103 (ec96553_2064_1_350 g) ec96553_2064_1_143 ec96553_2064_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_2064_1_475 g) ec96553_2064_1_78 ec96553_2064_1_143 (ec96553_2064_1_477 g ec96553_2064_1_54 ec96553_2064_1_110 (nat_lit 851) (ec96553_2064_1_476 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) (ec96553_2064_1_524 g)))) (ec96553_2064_1_477 g (ec96553_2064_1_342 g) ec96553_2064_1_138 (nat_lit 128) (ec96553_2064_1_476 g ec96553_2064_1_8 (ec96553_2064_1_342 g) ec96553_2064_1_177 (ec96553_2064_1_517 g))) (ec96553_2064_1_114 (ec96553_2064_1_479 g) ec96553_2064_1_370 ec96553_2064_1_103 (ec96553_2064_1_350 g) ec96553_2064_1_135 ec96553_2064_1_226 (ec96553_2064_1_492 g ec96553_2064_1_54 ec96553_2064_1_101 (nat_lit 851) (ec96553_2064_1_490 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) (ec96553_2064_1_527 g))) (ec96553_2064_1_492 g (ec96553_2064_1_342 g) ec96553_2064_1_185 (nat_lit 128) (ec96553_2064_1_490 g ec96553_2064_1_35 (ec96553_2064_1_342 g) (ec96553_2064_1_432 g) (ec96553_2064_1_491 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_2064_1_489 g) ec96553_2064_1_263 ec96553_2064_1_283 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_2064_1_489 g) ec96553_2064_1_103 (ec96553_2064_1_388 g) ec96553_2064_1_143 ec96553_2064_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_2064_1_489 g) ec96553_2064_1_78 ec96553_2064_1_143 (ec96553_2064_1_493 g ec96553_2064_1_54 ec96553_2064_1_110 (nat_lit 851) (ec96553_2064_1_488 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) (ec96553_2064_1_527 g)))) (ec96553_2064_1_493 g (ec96553_2064_1_369 g) ec96553_2064_1_138 (nat_lit 128) (ec96553_2064_1_488 g ec96553_2064_1_8 (ec96553_2064_1_369 g) ec96553_2064_1_177 (ec96553_2064_1_520 g))) (ec96553_2064_1_114 (ec96553_2064_1_478 g) ec96553_2064_1_370 ec96553_2064_1_103 (ec96553_2064_1_388 g) ec96553_2064_1_135 ec96553_2064_1_226 (ec96553_2064_1_486 g ec96553_2064_1_54 ec96553_2064_1_101 (nat_lit 851) (ec96553_2064_1_482 g (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4428)) (ec96553_2064_1_526 g))) (ec96553_2064_1_486 g (ec96553_2064_1_369 g) ec96553_2064_1_185 (nat_lit 128) (ec96553_2064_1_482 g ec96553_2064_1_35 (ec96553_2064_1_369 g) ec96553_2064_1_367 (ec96553_2064_1_481 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec96553_2064_1_539 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_2064_1_480 g) ec96553_2064_1_269 Bool.true (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_2064_1_480 g) ec96553_2064_1_317 (ec96553_2064_1_369 g) ec96553_2064_1_174 ec96553_2064_1_199 (ec96553_2064_1_482 g ec96553_2064_1_8 ec96553_2064_1_317 ec96553_2064_1_177 (ec96553_2064_1_519 g)) (ec96553_2064_1_484 g ec96553_2064_1_35 (ec96553_2064_1_369 g) ec96553_2064_1_367 (ec96553_2064_1_481 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true ec96553_2064_1_312 (ec96553_2064_1_362 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec96553_2064_1_360 g) ec96553_2064_1_311 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec96553_2064_1_42 ec96553_2064_1_361 (Nat.add ec96553_2064_1_108 ec96553_2064_1_239) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_2064_1_312 (nat_lit 0) (ec96553_2064_1_50 ec96553_2064_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec96553_2064_1_420) (ec96553_2064_1_410 ec96553_2064_1_2 ec96553_2064_1_312 ec96553_2064_1_162 ec96553_2064_1_417) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_2064_1_420 ec96553_2064_1_108 ec96553_2064_1_239 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec96553_2064_1_420 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_2064_1_54 (nat_lit 0) ec96553_2064_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec96553_2064_1_420) (ec96553_2064_1_409 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec96553_2064_1_499) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_2064_1_420 ec96553_2064_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec96553_2064_1_312) ec96553_2064_1_63 ec96553_2064_1_169 (ec96553_2064_1_410 (nat_lit 1) ec96553_2064_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec96553_2064_1_499) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_2064_1_420 ec96553_2064_1_312 ec96553_2064_1_107 (nat_lit 100) (ec96553_2064_1_409 ec96553_2064_1_2 ec96553_2064_1_312 ec96553_2064_1_162 ec96553_2064_1_417)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec96553_2064_1_312 ec96553_2064_1_54 Bool.false (nat_lit 1) (nat_lit 99) ec96553_2064_1_428)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_2064_1_489 g) ec96553_2064_1_269 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_2064_1_489 g) (ec96553_2064_1_369 g) (ec96553_2064_1_342 g) ec96553_2064_1_174 ec96553_2064_1_199 (ec96553_2064_1_490 g ec96553_2064_1_8 (ec96553_2064_1_369 g) ec96553_2064_1_177 (ec96553_2064_1_520 g)) (ec96553_2064_1_488 g ec96553_2064_1_35 (ec96553_2064_1_342 g) (ec96553_2064_1_432 g) (ec96553_2064_1_491 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec96553_2064_1_362 g) (ec96553_2064_1_323 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec96553_2064_1_362 g) (ec96553_2064_1_323 g) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec96553_2064_1_54 (ec96553_2064_1_323 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_2064_1_475 g) ec96553_2064_1_264 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_2064_1_475 g) (ec96553_2064_1_342 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_2064_1_321 g)) ec96553_2064_1_174 ec96553_2064_1_185 (ec96553_2064_1_473 g ec96553_2064_1_8 (ec96553_2064_1_342 g) ec96553_2064_1_177 (ec96553_2064_1_517 g)) (ec96553_2064_1_473 g ec96553_2064_1_35 (ec96553_2064_1_321 g) (ec96553_2064_1_401 g) (ec96553_2064_1_474 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec96553_2064_1_315 g)).1))))))) (ec96553_2064_1_463 g ec96553_2064_1_214 ec96553_2064_1_298 Bool.true Bool.false (ec96553_2064_1_465 g ec96553_2064_1_166 Bool.true (nat_lit 802383) (ec96553_2064_1_464 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_2064_1_54 (nat_lit 0) ec96553_2064_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_2064_1_461 g)) (ec96553_2064_1_525 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec96553_2064_1_465 g ec96553_2064_1_273 Bool.false (nat_lit 2047) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_2064_1_461 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec96553_2064_1_252 g)) (ec96553_2064_1_321 g) ec96553_2064_1_224 ec96553_2064_1_167 (ec96553_2064_1_467 g (ec96553_2064_1_252 g) ec96553_2064_1_202 (nat_lit 3) (ec96553_2064_1_459 g ec96553_2064_1_34 (ec96553_2064_1_252 g) (ec96553_2064_1_368 g) (ec96553_2064_1_462 g))) (ec96553_2064_1_458 g ec96553_2064_1_16 (ec96553_2064_1_321 g) ec96553_2064_1_150 (ec96553_2064_1_512 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec96553_2064_1_238 g) ec96553_2064_1_40 (@Eq.refl.{1} Bool Bool.true)).2.2.1)))) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_2064_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec96553_2064_1_360 g) ec96553_2064_1_311 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec96553_2064_1_360 g) ec96553_2064_1_311) (ec96553_2064_1_549 g)

theorem ec96553_2064_1_551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec96553_2064_1_222 (ec96553_2064_1_178 (ec96553_2064_1_6 g) ec96553_2064_1_40)) ec96553_2064_1_311 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec96553_2064_1_222 (ec96553_2064_1_178 (ec96553_2064_1_6 g) ec96553_2064_1_40)) ec96553_2064_1_311) (@LE.le.{0} Real Real.instLE (ec96553_2064_1_360 g) ec96553_2064_1_311) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec96553_2064_1_222 (ec96553_2064_1_178 (ec96553_2064_1_6 g) ec96553_2064_1_40)) ec96553_2064_1_311) (@LE.le.{0} Real Real.instLE (ec96553_2064_1_360 g) ec96553_2064_1_311)) (@congrArg.{1, 1} Real Prop (ec96553_2064_1_6 g) (ec96553_2064_1_238 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec96553_2064_1_222 (ec96553_2064_1_178 _a ec96553_2064_1_40)) ec96553_2064_1_311) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))) (ec96553_2064_1_550 g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma rho_small : g.scale.rho ≤ 1 / 100 := by
  exact ((by (try delta OAI.NumberTheory.ABC.Scale.rho); exact (ec96553_2064_1_551 g)))

variable (T : ℕ)

lemma inc_inj : Function.Injective (g.inc T) :=
  fun _ _ h ↦ Mon.ext (congrArg (fun c : g.Deep T ↦ c.val) h)

lemma three_depth_le : 3 * g.depth T ≤ T :=
  OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.three_J_le_nat g.rho_pos.le g.rho_small T

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


