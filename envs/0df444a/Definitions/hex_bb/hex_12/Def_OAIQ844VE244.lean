-- Prove2me | Definitions.hex_bb.hex_12.Def_OAIQ844VE244
-- name    : OAIQ844VE244
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:55:39.158481+00:00
-- url     : https://prove2.me/theorems/bb1230b1-0ef4-59af-a997-2b7f58859395
-- title:
--   Definitions bundle OAIQ844VE244 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 697 declarations of OpenAI's Lean: 359 definitions and 338 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec96553_4398_1_187` and 319 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE226` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE258`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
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
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Perfect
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0c.hex_f0.Def_OAIQ844VE226

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable (T : ℕ)

@[reducible] noncomputable def ec96553_4398_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_70

@[reducible] noncomputable def ec96553_4398_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_46

@[reducible] noncomputable def ec96553_4398_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_70

@[reducible] noncomputable def ec96553_4398_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_46

@[reducible] noncomputable def ec96553_4398_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_63

@[reducible] noncomputable def ec96553_4398_1_92 :
    Nat :=
  ec96553_4398_1_86 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_104 :
    Nat :=
  ec96553_4398_1_88 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_107 :
    Nat :=
  ec96553_4398_1_73 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_111 :
    Nat :=
  ec96553_4398_1_76 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_90

@[reducible] noncomputable def ec96553_4398_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_90

@[reducible] noncomputable def ec96553_4398_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_113

@[reducible] noncomputable def ec96553_4398_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_108

@[reducible] noncomputable def ec96553_4398_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_109

@[reducible] noncomputable def ec96553_4398_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_108

@[reducible] noncomputable def ec96553_4398_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_95

@[reducible] noncomputable def ec96553_4398_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_110

@[reducible] noncomputable def ec96553_4398_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_94

@[reducible] noncomputable def ec96553_4398_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_95

@[reducible] noncomputable def ec96553_4398_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_98

@[reducible] noncomputable def ec96553_4398_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_91

@[reducible] noncomputable def ec96553_4398_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_109

@[reducible] noncomputable def ec96553_4398_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_94

@[reducible] noncomputable def ec96553_4398_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_110

@[reducible] noncomputable def ec96553_4398_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_98

@[reducible] noncomputable def ec96553_4398_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_91

@[reducible] noncomputable def ec96553_4398_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_113

theorem ec96553_4398_1_147 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec96553_4398_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 212628) ec96553_4398_1_94

theorem ec96553_4398_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec96553_4398_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 212628) ec96553_4398_1_94

theorem ec96553_4398_1_150 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_4398_1_91) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec96553_4398_1_91

@[reducible] noncomputable def ec96553_4398_1_151 :
    Nat :=
  ec96553_4398_1_146 (nat_lit 1)

theorem ec96553_4398_1_152 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_4398_1_91) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec96553_4398_1_91 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec96553_4398_1_91

theorem ec96553_4398_1_154 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_4398_1_91), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 s ec96553_4398_1_91 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec96553_4398_1_91

@[reducible] noncomputable def ec96553_4398_1_155 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec96553_4398_1_104

@[reducible] noncomputable def ec96553_4398_1_156 :
    Nat :=
  ec96553_4398_1_116 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_157 :
    Nat :=
  ec96553_4398_1_128 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_158 :
    Nat :=
  ec96553_4398_1_117 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_161 :
    Nat :=
  ec96553_4398_1_119 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_162 :
    Nat :=
  ec96553_4398_1_143 (nat_lit 1)

theorem ec96553_4398_1_164 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_4398_1_91) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec96553_4398_1_91

@[reducible] noncomputable def ec96553_4398_1_165 :
    Nat :=
  ec96553_4398_1_124 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_166 :
    Nat :=
  ec96553_4398_1_136 (nat_lit 1)

theorem ec96553_4398_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_97) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9524) ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_168 :
    Nat :=
  ec96553_4398_1_115 (nat_lit 1)

theorem ec96553_4398_1_170 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec96553_4398_1_94), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 s ec96553_4398_1_94 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 212628) ec96553_4398_1_94

@[reducible] noncomputable def ec96553_4398_1_174 :
    Nat :=
  ec96553_4398_1_135 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_177 :
    Nat :=
  ec96553_4398_1_73 ec96553_4398_1_11

@[reducible] noncomputable def ec96553_4398_1_178 :
    Nat :=
  ec96553_4398_1_129 (nat_lit 1)

theorem ec96553_4398_1_179 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_4398_1_91) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec96553_4398_1_91

@[reducible] noncomputable def ec96553_4398_1_180 :
    Nat :=
  ec96553_4398_1_125 (nat_lit 1)

theorem ec96553_4398_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec96553_4398_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 212628) ec96553_4398_1_94

@[reducible] noncomputable def ec96553_4398_1_182 :
    Nat :=
  Nat.mul (nat_lit 1267650600228229401496703205375) ec96553_4398_1_111

theorem ec96553_4398_1_183 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_97) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9524) ec96553_4398_1_97 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9524) ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_185 :
    Nat :=
  ec96553_4398_1_86 ec96553_4398_1_23

@[reducible] noncomputable def ec96553_4398_1_187 :
    Nat :=
  ec96553_4398_1_140 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_188 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_107

theorem ec96553_4398_1_189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_97), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 s ec96553_4398_1_97 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9524) ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_190 :
    Nat :=
  ec96553_4398_1_139 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_191 :
    Nat :=
  ec96553_4398_1_75 ec96553_4398_1_23

theorem ec96553_4398_1_192 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_97) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9524) ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_193 :
    Nat :=
  ec96553_4398_1_137 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_195 :
    Nat :=
  ec96553_4398_1_118 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_196 :
    Nat :=
  ec96553_4398_1_141 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_197 :
    Nat :=
  ec96553_4398_1_138 (nat_lit 1)

theorem ec96553_4398_1_198 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_97) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9524) ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_199 :
    Nat :=
  ec96553_4398_1_134 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_201 :
    Nat :=
  ec96553_4398_1_126 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_200

@[reducible] noncomputable def ec96553_4398_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_163

@[reducible] noncomputable def ec96553_4398_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_176

@[reducible] noncomputable def ec96553_4398_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_184

@[reducible] noncomputable def ec96553_4398_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_184

@[reducible] noncomputable def ec96553_4398_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_149

@[reducible] noncomputable def ec96553_4398_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_176

@[reducible] noncomputable def ec96553_4398_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_149

@[reducible] noncomputable def ec96553_4398_1_211 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_172

@[reducible] noncomputable def ec96553_4398_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_163

@[reducible] noncomputable def ec96553_4398_1_213 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_200

@[reducible] noncomputable def ec96553_4398_1_214 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_172

@[reducible] noncomputable def ec96553_4398_1_215 :
    Nat :=
  Nat.mul (nat_lit 297) ec96553_4398_1_151

@[reducible] noncomputable def ec96553_4398_1_216 :
    Nat :=
  ec96553_4398_1_143 ec96553_4398_1_15

@[reducible] noncomputable def ec96553_4398_1_218 :
    Nat :=
  Nat.mul (nat_lit 2253) ec96553_4398_1_197

@[reducible] noncomputable def ec96553_4398_1_219 :
    Nat :=
  ec96553_4398_1_214 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_220 :
    Nat :=
  ec96553_4398_1_207 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_221 :
    Nat :=
  Nat.mul (nat_lit 53125) ec96553_4398_1_190

@[reducible] noncomputable def ec96553_4398_1_224 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_168

@[reducible] noncomputable def ec96553_4398_1_226 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_4398_1_201

@[reducible] noncomputable def ec96553_4398_1_229 :
    Nat :=
  ec96553_4398_1_203 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_230 :
    Nat :=
  ec96553_4398_1_136 ec96553_4398_1_15

@[reducible] noncomputable def ec96553_4398_1_233 :
    Nat :=
  ec96553_4398_1_210 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_234 :
    Nat :=
  ec96553_4398_1_212 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_237 :
    Nat :=
  ec96553_4398_1_140 ec96553_4398_1_23

@[reducible] noncomputable def ec96553_4398_1_238 :
    Nat :=
  ec96553_4398_1_206 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_239 :
    Nat :=
  ec96553_4398_1_205 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_240 :
    Nat :=
  ec96553_4398_1_115 ec96553_4398_1_14

@[reducible] noncomputable def ec96553_4398_1_241 :
    Nat :=
  Nat.mul (nat_lit 53125) ec96553_4398_1_178

@[reducible] noncomputable def ec96553_4398_1_242 :
    Nat :=
  ec96553_4398_1_125 ec96553_4398_1_16

@[reducible] noncomputable def ec96553_4398_1_243 :
    Nat :=
  ec96553_4398_1_117 ec96553_4398_1_10

@[reducible] noncomputable def ec96553_4398_1_244 :
    Nat :=
  ec96553_4398_1_213 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_246 :
    Nat :=
  ec96553_4398_1_124 ec96553_4398_1_12

@[reducible] noncomputable def ec96553_4398_1_247 :
    Nat :=
  Nat.mul (nat_lit 68719476736) ec96553_4398_1_177

@[reducible] noncomputable def ec96553_4398_1_250 :
    Nat :=
  ec96553_4398_1_118 ec96553_4398_1_2

@[reducible] noncomputable def ec96553_4398_1_251 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_185

@[reducible] noncomputable def ec96553_4398_1_254 :
    Nat :=
  Nat.mul (nat_lit 4) ec96553_4398_1_191

@[reducible] noncomputable def ec96553_4398_1_255 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_4398_1_162

@[reducible] noncomputable def ec96553_4398_1_257 :
    Nat :=
  ec96553_4398_1_126 ec96553_4398_1_25

@[reducible] noncomputable def ec96553_4398_1_258 :
    Nat :=
  ec96553_4398_1_119 ec96553_4398_1_16

@[reducible] noncomputable def ec96553_4398_1_260 :
    Nat :=
  ec96553_4398_1_134 ec96553_4398_1_25

@[reducible] noncomputable def ec96553_4398_1_261 :
    Nat :=
  Nat.mul (nat_lit 1267650600228229401496703205375) ec96553_4398_1_156

@[reducible] noncomputable def ec96553_4398_1_263 :
    Nat :=
  ec96553_4398_1_211 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_264 :
    Nat :=
  Nat.mul (nat_lit 2253) ec96553_4398_1_158

@[reducible] noncomputable def ec96553_4398_1_265 :
    Nat :=
  ec96553_4398_1_138 ec96553_4398_1_10

@[reducible] noncomputable def ec96553_4398_1_266 :
    Nat :=
  ec96553_4398_1_146 ec96553_4398_1_2

@[reducible] noncomputable def ec96553_4398_1_267 :
    Nat :=
  ec96553_4398_1_129 ec96553_4398_1_29

@[reducible] noncomputable def ec96553_4398_1_268 :
    Nat :=
  ec96553_4398_1_141 ec96553_4398_1_0

@[reducible] noncomputable def ec96553_4398_1_269 :
    Nat :=
  ec96553_4398_1_139 ec96553_4398_1_29

@[reducible] noncomputable def ec96553_4398_1_270 :
    Nat :=
  ec96553_4398_1_209 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_271 :
    Nat :=
  ec96553_4398_1_135 ec96553_4398_1_0

@[reducible] noncomputable def ec96553_4398_1_272 :
    Nat :=
  ec96553_4398_1_208 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_274 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_4398_1_166

@[reducible] noncomputable def ec96553_4398_1_276 :
    Nat :=
  ec96553_4398_1_202 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_277 :
    Nat → Nat :=
  Nat.add ec96553_4398_1_274

@[reducible] noncomputable def ec96553_4398_1_280 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1267650600228229401496703205374)) ec96553_4398_1_188

@[reducible] noncomputable def ec96553_4398_1_282 :
    Nat → Nat :=
  Nat.add ec96553_4398_1_221

theorem ec96553_4398_1_283 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec96553_4398_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec96553_4398_1_285 :
    Nat :=
  ec96553_4398_1_206 ec96553_4398_1_9

@[reducible] noncomputable def ec96553_4398_1_286 :
    Nat :=
  ec96553_4398_1_129 ec96553_4398_1_55

@[reducible] noncomputable def ec96553_4398_1_287 :
    Nat :=
  ec96553_4398_1_125 ec96553_4398_1_52

@[reducible] noncomputable def ec96553_4398_1_288 :
    Nat :=
  ec96553_4398_1_210 ec96553_4398_1_13

@[reducible] noncomputable def ec96553_4398_1_289 :
    Nat :=
  ec96553_4398_1_202 ec96553_4398_1_4

@[reducible] noncomputable def ec96553_4398_1_290 :
    Nat :=
  ec96553_4398_1_140 ec96553_4398_1_46

@[reducible] noncomputable def ec96553_4398_1_291 :
    Nat :=
  ec96553_4398_1_207 ec96553_4398_1_9

@[reducible] noncomputable def ec96553_4398_1_292 :
    Nat :=
  ec96553_4398_1_212 ec96553_4398_1_18

@[reducible] noncomputable def ec96553_4398_1_293 :
    Nat :=
  Nat.mul (nat_lit 16) ec96553_4398_1_267

@[reducible] noncomputable def ec96553_4398_1_295 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_216

@[reducible] noncomputable def ec96553_4398_1_296 :
    Nat :=
  ec96553_4398_1_126 ec96553_4398_1_62

@[reducible] noncomputable def ec96553_4398_1_297 :
    Nat :=
  ec96553_4398_1_214 ec96553_4398_1_28

@[reducible] noncomputable def ec96553_4398_1_298 :
    Nat :=
  ec96553_4398_1_136 ec96553_4398_1_57

@[reducible] noncomputable def ec96553_4398_1_299 :
    Nat :=
  ec96553_4398_1_134 ec96553_4398_1_62

@[reducible] noncomputable def ec96553_4398_1_300 :
    Nat :=
  ec96553_4398_1_135 ec96553_4398_1_66

@[reducible] noncomputable def ec96553_4398_1_301 :
    Nat :=
  ec96553_4398_1_128 ec96553_4398_1_46

@[reducible] noncomputable def ec96553_4398_1_302 :
    Nat :=
  ec96553_4398_1_116 ec96553_4398_1_71

@[reducible] noncomputable def ec96553_4398_1_303 :
    Nat :=
  ec96553_4398_1_205 ec96553_4398_1_19

@[reducible] noncomputable def ec96553_4398_1_304 :
    Nat :=
  ec96553_4398_1_203 ec96553_4398_1_18

@[reducible] noncomputable def ec96553_4398_1_305 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_239

@[reducible] noncomputable def ec96553_4398_1_306 :
    Nat :=
  ec96553_4398_1_213 ec96553_4398_1_4

@[reducible] noncomputable def ec96553_4398_1_307 :
    Nat :=
  Nat.mul (nat_lit 68719476736) ec96553_4398_1_240

@[reducible] noncomputable def ec96553_4398_1_308 :
    Nat :=
  Nat.mul (nat_lit 2317) ec96553_4398_1_244

@[reducible] noncomputable def ec96553_4398_1_309 :
    Nat :=
  ec96553_4398_1_141 ec96553_4398_1_66

@[reducible] noncomputable def ec96553_4398_1_310 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_265

@[reducible] noncomputable def ec96553_4398_1_311 :
    Nat :=
  Nat.mul (nat_lit 2253) ec96553_4398_1_276

@[reducible] noncomputable def ec96553_4398_1_312 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec96553_4398_1_220

@[reducible] noncomputable def ec96553_4398_1_313 :
    Nat :=
  ec96553_4398_1_118 ec96553_4398_1_61

@[reducible] noncomputable def ec96553_4398_1_314 :
    Nat :=
  ec96553_4398_1_143 ec96553_4398_1_57

@[reducible] noncomputable def ec96553_4398_1_315 :
    Nat :=
  ec96553_4398_1_124 ec96553_4398_1_59

@[reducible] noncomputable def ec96553_4398_1_316 :
    Nat :=
  Nat.mul (nat_lit 1485) ec96553_4398_1_263

@[reducible] noncomputable def ec96553_4398_1_317 :
    Nat :=
  Nat.mul (nat_lit 2125) ec96553_4398_1_272

@[reducible] noncomputable def ec96553_4398_1_318 :
    Nat :=
  ec96553_4398_1_139 ec96553_4398_1_55

@[reducible] noncomputable def ec96553_4398_1_319 :
    Nat :=
  ec96553_4398_1_146 ec96553_4398_1_61

@[reducible] noncomputable def ec96553_4398_1_320 :
    Nat :=
  ec96553_4398_1_117 ec96553_4398_1_49

@[reducible] noncomputable def ec96553_4398_1_321 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_229

@[reducible] noncomputable def ec96553_4398_1_322 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_4398_1_272

@[reducible] noncomputable def ec96553_4398_1_323 :
    Nat :=
  Nat.mul (nat_lit 2317) ec96553_4398_1_270

@[reducible] noncomputable def ec96553_4398_1_324 :
    Nat :=
  ec96553_4398_1_137 ec96553_4398_1_59

@[reducible] noncomputable def ec96553_4398_1_325 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_4398_1_268

@[reducible] noncomputable def ec96553_4398_1_326 :
    Nat :=
  ec96553_4398_1_138 ec96553_4398_1_49

@[reducible] noncomputable def ec96553_4398_1_327 :
    Nat :=
  ec96553_4398_1_211 ec96553_4398_1_28

@[reducible] noncomputable def ec96553_4398_1_328 :
    Nat :=
  ec96553_4398_1_208 ec96553_4398_1_13

@[reducible] noncomputable def ec96553_4398_1_329 :
    Nat :=
  Nat.mul (nat_lit 53125) ec96553_4398_1_234

theorem ec96553_4398_1_330 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec96553_4398_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec96553_4398_1_283 g).2.1

@[reducible] noncomputable def ec96553_4398_1_331 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 87112285931760246646623899502395223179263)) ec96553_4398_1_224

@[reducible] noncomputable def ec96553_4398_1_332 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec96553_4398_1_251

@[reducible] noncomputable def ec96553_4398_1_333 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_320

@[reducible] noncomputable def ec96553_4398_1_335 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_4398_1_296

@[reducible] noncomputable def ec96553_4398_1_336 :
    Nat :=
  ec96553_4398_1_205 ec96553_4398_1_67

@[reducible] noncomputable def ec96553_4398_1_337 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_4398_1_319

@[reducible] noncomputable def ec96553_4398_1_338 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_314

@[reducible] noncomputable def ec96553_4398_1_339 :
    Nat :=
  ec96553_4398_1_213 ec96553_4398_1_58

@[reducible] noncomputable def ec96553_4398_1_340 :
    Nat :=
  ec96553_4398_1_202 ec96553_4398_1_58

@[reducible] noncomputable def ec96553_4398_1_341 :
    Nat :=
  ec96553_4398_1_203 ec96553_4398_1_45

@[reducible] noncomputable def ec96553_4398_1_342 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_4398_1_327

@[reducible] noncomputable def ec96553_4398_1_343 :
    Nat :=
  Nat.add ec96553_4398_1_292 (nat_lit 0)

@[reducible] noncomputable def ec96553_4398_1_344 :
    Nat :=
  ec96553_4398_1_212 ec96553_4398_1_45

@[reducible] noncomputable def ec96553_4398_1_345 :
    Nat :=
  Nat.mul (nat_lit 68719476736) ec96553_4398_1_302

@[reducible] noncomputable def ec96553_4398_1_346 :
    Nat :=
  ec96553_4398_1_211 ec96553_4398_1_60

@[reducible] noncomputable def ec96553_4398_1_347 :
    Nat :=
  ec96553_4398_1_210 ec96553_4398_1_65

@[reducible] noncomputable def ec96553_4398_1_348 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_4398_1_300

@[reducible] noncomputable def ec96553_4398_1_349 :
    Nat :=
  ec96553_4398_1_214 ec96553_4398_1_60

@[reducible] noncomputable def ec96553_4398_1_350 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_303

@[reducible] noncomputable def ec96553_4398_1_351 :
    Nat :=
  ec96553_4398_1_209 ec96553_4398_1_67

@[reducible] noncomputable def ec96553_4398_1_352 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_299

@[reducible] noncomputable def ec96553_4398_1_353 :
    Nat :=
  ec96553_4398_1_207 ec96553_4398_1_51

@[reducible] noncomputable def ec96553_4398_1_354 :
    Nat :=
  Nat.mul (nat_lit 128) ec96553_4398_1_313

@[reducible] noncomputable def ec96553_4398_1_355 :
    Nat :=
  Nat.mul (nat_lit 16) ec96553_4398_1_286

@[reducible] noncomputable def ec96553_4398_1_356 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_4398_1_301

@[reducible] noncomputable def ec96553_4398_1_357 :
    Nat :=
  ec96553_4398_1_206 ec96553_4398_1_51

@[reducible] noncomputable def ec96553_4398_1_358 :
    Nat :=
  ec96553_4398_1_208 ec96553_4398_1_65

@[reducible] noncomputable def ec96553_4398_1_359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12)) ec96553_4398_1_305

@[reducible] noncomputable def ec96553_4398_1_360 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 52100)) ec96553_4398_1_321

@[reducible] noncomputable def ec96553_4398_1_362 :
    Nat :=
  ec96553_4398_1_211 ec96553_4398_1_93

@[reducible] noncomputable def ec96553_4398_1_363 :
    Nat :=
  ec96553_4398_1_209 ec96553_4398_1_102

@[reducible] noncomputable def ec96553_4398_1_364 :
    Nat :=
  ec96553_4398_1_214 ec96553_4398_1_93

@[reducible] noncomputable def ec96553_4398_1_365 :
    Nat :=
  ec96553_4398_1_213 ec96553_4398_1_96

@[reducible] noncomputable def ec96553_4398_1_366 :
    Nat :=
  ec96553_4398_1_207 ec96553_4398_1_99

@[reducible] noncomputable def ec96553_4398_1_367 :
    Nat :=
  ec96553_4398_1_210 ec96553_4398_1_89

@[reducible] noncomputable def ec96553_4398_1_368 :
    Nat :=
  ec96553_4398_1_208 ec96553_4398_1_89

@[reducible] noncomputable def ec96553_4398_1_369 :
    Nat :=
  ec96553_4398_1_203 ec96553_4398_1_114

@[reducible] noncomputable def ec96553_4398_1_370 :
    Nat :=
  ec96553_4398_1_205 ec96553_4398_1_102

@[reducible] noncomputable def ec96553_4398_1_371 :
    Nat :=
  ec96553_4398_1_202 ec96553_4398_1_96

@[reducible] noncomputable def ec96553_4398_1_372 :
    Nat :=
  Nat.mul (nat_lit 36) ec96553_4398_1_336

@[reducible] noncomputable def ec96553_4398_1_373 :
    Nat :=
  ec96553_4398_1_206 ec96553_4398_1_99

@[reducible] noncomputable def ec96553_4398_1_375 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_341

@[reducible] noncomputable def ec96553_4398_1_376 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_340

@[reducible] noncomputable def ec96553_4398_1_377 :
    Nat :=
  ec96553_4398_1_30 ec96553_4398_1_343

@[reducible] noncomputable def ec96553_4398_1_378 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_350

@[reducible] noncomputable def ec96553_4398_1_379 :
    Nat :=
  Nat.mul (nat_lit 68719476736) ec96553_4398_1_366

@[reducible] noncomputable def ec96553_4398_1_382 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_364

@[reducible] noncomputable def ec96553_4398_1_384 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_363

@[reducible] noncomputable def ec96553_4398_1_386 :
    Nat :=
  Nat.add ec96553_4398_1_254 ec96553_4398_1_92

@[reducible] noncomputable def ec96553_4398_1_388 :
    Nat :=
  Nat.mul (nat_lit 64) ec96553_4398_1_367

@[reducible] noncomputable def ec96553_4398_1_392 :
    Nat :=
  Nat.mul (nat_lit 16) ec96553_4398_1_369

@[reducible] noncomputable def ec96553_4398_1_404 :
    Nat :=
  Nat.add ec96553_4398_1_182 ec96553_4398_1_247

@[reducible] noncomputable def ec96553_4398_1_405 :
    Nat :=
  Nat.add ec96553_4398_1_196 ec96553_4398_1_271

@[reducible] noncomputable def ec96553_4398_1_406 :
    Nat :=
  Nat.add ec96553_4398_1_180 ec96553_4398_1_258

@[reducible] noncomputable def ec96553_4398_1_408 :
    Nat :=
  Nat.add ec96553_4398_1_193 ec96553_4398_1_324

@[reducible] noncomputable def ec96553_4398_1_413 :
    Nat :=
  Nat.add ec96553_4398_1_157 ec96553_4398_1_290

@[reducible] noncomputable def ec96553_4398_1_414 :
    Nat :=
  Nat.add ec96553_4398_1_315 ec96553_4398_1_193

@[reducible] noncomputable def ec96553_4398_1_418 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec96553_4398_1_405

@[reducible] noncomputable def ec96553_4398_1_420 :
    Nat :=
  Nat.add ec96553_4398_1_230 ec96553_4398_1_314

@[reducible] noncomputable def ec96553_4398_1_421 :
    Nat :=
  Nat.add ec96553_4398_1_261 ec96553_4398_1_307

@[reducible] noncomputable def ec96553_4398_1_422 :
    Nat :=
  Nat.add ec96553_4398_1_264 ec96553_4398_1_310

@[reducible] noncomputable def ec96553_4398_1_423 :
    Nat :=
  Nat.add ec96553_4398_1_345 ec96553_4398_1_168

@[reducible] noncomputable def ec96553_4398_1_424 :
    Nat :=
  Nat.add ec96553_4398_1_269 ec96553_4398_1_286

@[reducible] noncomputable def ec96553_4398_1_425 :
    Nat :=
  Nat.add ec96553_4398_1_243 ec96553_4398_1_326

@[reducible] noncomputable def ec96553_4398_1_427 :
    Nat :=
  Nat.add ec96553_4398_1_298 ec96553_4398_1_216

@[reducible] noncomputable def ec96553_4398_1_428 :
    Nat :=
  ec96553_4398_1_282 ec96553_4398_1_293

@[reducible] noncomputable def ec96553_4398_1_429 :
    Nat :=
  Nat.add ec96553_4398_1_287 ec96553_4398_1_242

@[reducible] noncomputable def ec96553_4398_1_430 :
    Nat :=
  ec96553_4398_1_277 ec96553_4398_1_295

@[reducible] noncomputable def ec96553_4398_1_431 :
    Nat :=
  Nat.add ec96553_4398_1_318 ec96553_4398_1_267

@[reducible] noncomputable def ec96553_4398_1_432 :
    Nat :=
  Nat.add ec96553_4398_1_263 ec96553_4398_1_297

@[reducible] noncomputable def ec96553_4398_1_433 :
    Nat :=
  Nat.add ec96553_4398_1_320 ec96553_4398_1_243

@[reducible] noncomputable def ec96553_4398_1_434 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec96553_4398_1_413

theorem ec96553_4398_1_435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606261690728444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606261690728444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_70 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)

theorem ec96553_4398_1_436 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) ec96553_4398_1_70 (ec96553_4398_1_385 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)

@[reducible] noncomputable def ec96553_4398_1_437 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_426

theorem ec96553_4398_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606261690728444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606261690728444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_70 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)

@[reducible] noncomputable def ec96553_4398_1_439 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_426

@[reducible] noncomputable def ec96553_4398_1_441 :
    Nat :=
  Nat.add ec96553_4398_1_344 ec96553_4398_1_229

@[reducible] noncomputable def ec96553_4398_1_442 :
    Nat :=
  Nat.add ec96553_4398_1_351 ec96553_4398_1_239

@[reducible] noncomputable def ec96553_4398_1_443 :
    Nat :=
  ec96553_4398_1_437 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_444 :
    Nat :=
  Nat.add ec96553_4398_1_333 ec96553_4398_1_264

@[reducible] noncomputable def ec96553_4398_1_445 :
    Nat :=
  Nat.add ec96553_4398_1_337 ec96553_4398_1_250

theorem ec96553_4398_1_446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec96553_4398_1_393 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec96553_4398_1_393 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

@[reducible] noncomputable def ec96553_4398_1_447 :
    Nat :=
  ec96553_4398_1_277 ec96553_4398_1_338

@[reducible] noncomputable def ec96553_4398_1_448 :
    Nat :=
  ec96553_4398_1_439 (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_449 :
    Nat :=
  Nat.add ec96553_4398_1_226 ec96553_4398_1_352

@[reducible] noncomputable def ec96553_4398_1_450 :
    Nat :=
  ec96553_4398_1_282 ec96553_4398_1_355

theorem ec96553_4398_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_440 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_440 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_440 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_440 g a)

@[reducible] noncomputable def ec96553_4398_1_452 :
    Nat :=
  Nat.add ec96553_4398_1_215 ec96553_4398_1_354

@[reducible] noncomputable def ec96553_4398_1_453 :
    Nat :=
  Nat.add ec96553_4398_1_335 ec96553_4398_1_260

@[reducible] noncomputable def ec96553_4398_1_454 :
    Nat :=
  Nat.add ec96553_4398_1_356 ec96553_4398_1_237

@[reducible] noncomputable def ec96553_4398_1_455 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec96553_4398_1_432

@[reducible] noncomputable def ec96553_4398_1_456 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_427

@[reducible] noncomputable def ec96553_4398_1_457 :
    Nat :=
  ec96553_4398_1_30 ec96553_4398_1_431

@[reducible] noncomputable def ec96553_4398_1_459 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_420

@[reducible] noncomputable def ec96553_4398_1_460 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_433

@[reducible] noncomputable def ec96553_4398_1_461 :
    Nat :=
  ec96553_4398_1_30 ec96553_4398_1_424

@[reducible] noncomputable def ec96553_4398_1_462 :
    Nat :=
  ec96553_4398_1_17 ec96553_4398_1_421

@[reducible] noncomputable def ec96553_4398_1_463 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_425

@[reducible] noncomputable def ec96553_4398_1_464 :
    Nat :=
  ec96553_4398_1_17 ec96553_4398_1_423

@[reducible] noncomputable def ec96553_4398_1_465 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_20

@[reducible] noncomputable def ec96553_4398_1_466 :
    Nat :=
  Nat.add ec96553_4398_1_325 ec96553_4398_1_348

@[reducible] noncomputable def ec96553_4398_1_467 :
    Nat :=
  Nat.add ec96553_4398_1_371 ec96553_4398_1_276

@[reducible] noncomputable def ec96553_4398_1_468 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_443

@[reducible] noncomputable def ec96553_4398_1_469 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_20

@[reducible] noncomputable def ec96553_4398_1_470 :
    Nat :=
  Nat.add ec96553_4398_1_312 ec96553_4398_1_357

@[reducible] noncomputable def ec96553_4398_1_472 :
    Nat :=
  Nat.add ec96553_4398_1_322 ec96553_4398_1_347

@[reducible] noncomputable def ec96553_4398_1_473 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec96553_4398_1_452

@[reducible] noncomputable def ec96553_4398_1_474 :
    Nat :=
  ec96553_4398_1_8 ec96553_4398_1_445

theorem ec96553_4398_1_475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec96553_4398_1_458 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_458 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_4398_1_458 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec96553_4398_1_458 g))) (And (@LT.lt.{0} Real Real.instLT (ec96553_4398_1_458 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec96553_4398_1_458 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_4398_1_458 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec96553_4398_1_458 g))) (@LE.le.{0} Real Real.instLE (ec96553_4398_1_458 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec96553_4398_1_458 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec96553_4398_1_458 g)

@[reducible] noncomputable def ec96553_4398_1_477 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_453

@[reducible] noncomputable def ec96553_4398_1_478 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec96553_4398_1_441

@[reducible] noncomputable def ec96553_4398_1_480 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2303)) ec96553_4398_1_442

@[reducible] noncomputable def ec96553_4398_1_481 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec96553_4398_1_449

@[reducible] noncomputable def ec96553_4398_1_482 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_4398_1_469

@[reducible] noncomputable def ec96553_4398_1_484 :
    Nat :=
  Nat.add ec96553_4398_1_376 ec96553_4398_1_311

@[reducible] noncomputable def ec96553_4398_1_488 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_47

@[reducible] noncomputable def ec96553_4398_1_489 :
    Nat :=
  Nat.add ec96553_4398_1_285 ec96553_4398_1_373

@[reducible] noncomputable def ec96553_4398_1_491 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_47

@[reducible] noncomputable def ec96553_4398_1_492 :
    Nat :=
  Nat.add ec96553_4398_1_379 ec96553_4398_1_238

@[reducible] noncomputable def ec96553_4398_1_493 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_467

@[reducible] noncomputable def ec96553_4398_1_495 :
    Nat :=
  ec96553_4398_1_26 ec96553_4398_1_468

@[reducible] noncomputable def ec96553_4398_1_498 :
    Nat :=
  ec96553_4398_1_17 ec96553_4398_1_470

@[reducible] noncomputable def ec96553_4398_1_499 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_472

@[reducible] noncomputable def ec96553_4398_1_500 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_100

@[reducible] noncomputable def ec96553_4398_1_501 :
    Nat :=
  Nat.add ec96553_4398_1_342 ec96553_4398_1_362

@[reducible] noncomputable def ec96553_4398_1_502 :
    Nat :=
  Nat.add ec96553_4398_1_317 ec96553_4398_1_388

@[reducible] noncomputable def ec96553_4398_1_504 :
    Nat :=
  Nat.mul (nat_lit 1) ec96553_4398_1_488

@[reducible] noncomputable def ec96553_4398_1_505 :
    Nat :=
  Nat.add ec96553_4398_1_316 ec96553_4398_1_382

@[reducible] noncomputable def ec96553_4398_1_506 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_4398_1_491

@[reducible] noncomputable def ec96553_4398_1_507 :
    Nat :=
  Nat.add ec96553_4398_1_339 ec96553_4398_1_365

@[reducible] noncomputable def ec96553_4398_1_508 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_100

@[reducible] noncomputable def ec96553_4398_1_509 :
    Nat :=
  Nat.add ec96553_4398_1_329 ec96553_4398_1_392

@[reducible] noncomputable def ec96553_4398_1_511 :
    Nat :=
  Nat.add ec96553_4398_1_368 ec96553_4398_1_358

@[reducible] noncomputable def ec96553_4398_1_512 :
    Nat :=
  Nat.add ec96553_4398_1_384 ec96553_4398_1_323

@[reducible] noncomputable def ec96553_4398_1_513 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_175

@[reducible] noncomputable def ec96553_4398_1_514 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_175

@[reducible] noncomputable def ec96553_4398_1_515 :
    Nat :=
  Nat.add ec96553_4398_1_378 ec96553_4398_1_359

@[reducible] noncomputable def ec96553_4398_1_517 :
    Nat :=
  Nat.add ec96553_4398_1_246 ec96553_4398_1_408

@[reducible] noncomputable def ec96553_4398_1_520 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_245

@[reducible] noncomputable def ec96553_4398_1_522 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_245

@[reducible] noncomputable def ec96553_4398_1_524 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_294

@[reducible] noncomputable def ec96553_4398_1_525 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_294

theorem ec96553_4398_1_527 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 ec96553_4398_1_110 ec96553_4398_1_486 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486

theorem ec96553_4398_1_528 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485

theorem ec96553_4398_1_530 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486

theorem ec96553_4398_1_531 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485

theorem ec96553_4398_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485

theorem ec96553_4398_1_533 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490

theorem ec96553_4398_1_534 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 ec96553_4398_1_113 ec96553_4398_1_485 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485

theorem ec96553_4398_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 ec96553_4398_1_108 ec96553_4398_1_490 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490

theorem ec96553_4398_1_537 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490

theorem ec96553_4398_1_538 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490

theorem ec96553_4398_1_541 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486

theorem ec96553_4398_1_543 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486

theorem ec96553_4398_1_545 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_542 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_542 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_4398_1_542

@[reducible] noncomputable def ec96553_4398_1_546 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_334

theorem ec96553_4398_1_547 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_542 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_542 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_4398_1_542

@[reducible] noncomputable def ec96553_4398_1_548 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_334

theorem ec96553_4398_1_549 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_542 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_542 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_4398_1_542

@[reducible] noncomputable def ec96553_4398_1_550 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_361

@[reducible] noncomputable def ec96553_4398_1_551 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_361

@[reducible] noncomputable def ec96553_4398_1_552 :
    Nat :=
  Nat.add ec96553_4398_1_462 ec96553_4398_1_331

@[reducible] noncomputable def ec96553_4398_1_556 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_381

@[reducible] noncomputable def ec96553_4398_1_557 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_4398_1_551

@[reducible] noncomputable def ec96553_4398_1_558 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_381

@[reducible] noncomputable def ec96553_4398_1_562 :
    Nat :=
  Nat.add ec96553_4398_1_353 ec96553_4398_1_489

theorem ec96553_4398_1_563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g) ec96553_4398_1_46 (ec96553_4398_1_529 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g)

theorem ec96553_4398_1_564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_46 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g)

theorem ec96553_4398_1_565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_46 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g)

@[reducible] noncomputable def ec96553_4398_1_566 :
    Nat :=
  Nat.add ec96553_4398_1_289 ec96553_4398_1_507

@[reducible] noncomputable def ec96553_4398_1_567 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_403

@[reducible] noncomputable def ec96553_4398_1_568 :
    Nat :=
  Nat.add ec96553_4398_1_511 ec96553_4398_1_288

@[reducible] noncomputable def ec96553_4398_1_569 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_403

@[reducible] noncomputable def ec96553_4398_1_576 :
    Nat :=
  ec96553_4398_1_437 ec96553_4398_1_416

@[reducible] noncomputable def ec96553_4398_1_578 :
    Nat :=
  ec96553_4398_1_439 ec96553_4398_1_416

@[reducible] noncomputable def ec96553_4398_1_579 :
    Nat :=
  Nat.add ec96553_4398_1_501 ec96553_4398_1_349

@[reducible] noncomputable def ec96553_4398_1_580 :
    Nat :=
  Nat.add ec96553_4398_1_377 ec96553_4398_1_478

@[reducible] noncomputable def ec96553_4398_1_581 :
    Nat :=
  ec96553_4398_1_17 ec96553_4398_1_562

@[reducible] noncomputable def ec96553_4398_1_582 :
    Nat :=
  Nat.add ec96553_4398_1_509 ec96553_4398_1_360

@[reducible] noncomputable def ec96553_4398_1_583 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_566

@[reducible] noncomputable def ec96553_4398_1_584 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_568

@[reducible] noncomputable def ec96553_4398_1_585 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_4398_1_576

@[reducible] noncomputable def ec96553_4398_1_586 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_4398_1_578

@[reducible] noncomputable def ec96553_4398_1_588 :
    Nat :=
  ec96553_4398_1_24 ec96553_4398_1_579

theorem ec96553_4398_1_593 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554

theorem ec96553_4398_1_594 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554

theorem ec96553_4398_1_595 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554

theorem ec96553_4398_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 ec96553_4398_1_172 ec96553_4398_1_554 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554

theorem ec96553_4398_1_597 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_592 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_4398_1_592

theorem ec96553_4398_1_598 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_592 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_592 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_4398_1_592

theorem ec96553_4398_1_599 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_592 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_592 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_592 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_4398_1_592

theorem ec96553_4398_1_600 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_4398_1_592

theorem ec96553_4398_1_601 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_592 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_592 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_4398_1_592

theorem ec96553_4398_1_602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_94 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_147 (ec96553_4398_1_575 g)

theorem ec96553_4398_1_603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_95 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g)

theorem ec96553_4398_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571

theorem ec96553_4398_1_607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_95 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g)

theorem ec96553_4398_1_608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_148 (ec96553_4398_1_575 g)

theorem ec96553_4398_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) ec96553_4398_1_94 (ec96553_4398_1_575 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_170 (ec96553_4398_1_575 g)

theorem ec96553_4398_1_611 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571

theorem ec96553_4398_1_612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) ec96553_4398_1_95 (ec96553_4398_1_573 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g)

theorem ec96553_4398_1_613 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571

theorem ec96553_4398_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 ec96553_4398_1_98 ec96553_4398_1_571 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571

theorem ec96553_4398_1_615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_94 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_181 (ec96553_4398_1_575 g)

theorem ec96553_4398_1_616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g)

theorem ec96553_4398_1_618 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_4398_1_609

theorem ec96553_4398_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_606 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_606 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_606 g)

theorem ec96553_4398_1_620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_606 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_606 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_606 g)

theorem ec96553_4398_1_621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_606 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_606 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_606 g)

theorem ec96553_4398_1_622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_605 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_605 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_605 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_605 g)

theorem ec96553_4398_1_623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_605 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_605 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_605 g)

theorem ec96553_4398_1_624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_605 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_605 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_605 g)

theorem ec96553_4398_1_625 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_609 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_609 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_4398_1_609

theorem ec96553_4398_1_626 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_609 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_4398_1_609

theorem ec96553_4398_1_628 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589

@[reducible] noncomputable def ec96553_4398_1_629 :
    Nat :=
  Nat.add ec96553_4398_1_448 ec96553_4398_1_488

theorem ec96553_4398_1_630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589 ec96553_4398_1_63 ec96553_4398_1_589 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589

theorem ec96553_4398_1_631 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589

@[reducible] noncomputable def ec96553_4398_1_635 :
    Nat :=
  Nat.add ec96553_4398_1_491 ec96553_4398_1_465

@[reducible] noncomputable def ec96553_4398_1_637 :
    Nat :=
  ec96553_4398_1_26 ec96553_4398_1_629

@[reducible] noncomputable def ec96553_4398_1_639 :
    Nat :=
  Nat.add ec96553_4398_1_512 ec96553_4398_1_480

@[reducible] noncomputable def ec96553_4398_1_640 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 126719)) ec96553_4398_1_635

@[reducible] noncomputable def ec96553_4398_1_643 :
    Nat :=
  Nat.add ec96553_4398_1_508 ec96553_4398_1_504

theorem ec96553_4398_1_644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) ec96553_4398_1_11 ec96553_4398_1_231 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) ec96553_4398_1_11 (ec96553_4398_1_1 g a) ec96553_4398_1_231 (ec96553_4398_1_436 g a)

theorem ec96553_4398_1_650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_164 (ec96553_4398_1_641 g)

theorem ec96553_4398_1_651 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642 d t :=
  ec96553_4398_1_164 ec96553_4398_1_642

theorem ec96553_4398_1_653 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_91 d) :=
  ec96553_4398_1_179 ec96553_4398_1_642

theorem ec96553_4398_1_654 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_91 d) :=
  ec96553_4398_1_150 ec96553_4398_1_642

theorem ec96553_4398_1_655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_91 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_150 (ec96553_4398_1_641 g)

theorem ec96553_4398_1_656 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642 ec96553_4398_1_91 ec96553_4398_1_642 :=
  ec96553_4398_1_154 ec96553_4398_1_642

theorem ec96553_4398_1_658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g) ec96553_4398_1_91 (ec96553_4398_1_641 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_154 (ec96553_4398_1_641 g)

theorem ec96553_4398_1_660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_91 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_179 (ec96553_4398_1_641 g)

theorem ec96553_4398_1_661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_657 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_657 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_657 g)

theorem ec96553_4398_1_662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec96553_4398_1_1 g a) (ec96553_4398_1_647 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_1 g a) (ec96553_4398_1_647 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec96553_4398_1_1 g a) (ec96553_4398_1_647 g)

theorem ec96553_4398_1_663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_657 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_657 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_657 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_657 g)

theorem ec96553_4398_1_664 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_659 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_4398_1_659

theorem ec96553_4398_1_665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_657 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_657 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_657 g)

theorem ec96553_4398_1_666 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec96553_4398_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_4398_1_659

@[reducible] noncomputable def ec96553_4398_1_669 :
    Nat :=
  Nat.add ec96553_4398_1_520 ec96553_4398_1_525

@[reducible] noncomputable def ec96553_4398_1_670 :
    Nat :=
  Nat.add ec96553_4398_1_500 ec96553_4398_1_550

@[reducible] noncomputable def ec96553_4398_1_671 :
    Nat :=
  Nat.add ec96553_4398_1_482 ec96553_4398_1_569

@[reducible] noncomputable def ec96553_4398_1_672 :
    Nat :=
  Nat.add ec96553_4398_1_513 ec96553_4398_1_550

@[reducible] noncomputable def ec96553_4398_1_673 :
    Nat :=
  Nat.add ec96553_4398_1_546 ec96553_4398_1_522

@[reducible] noncomputable def ec96553_4398_1_674 :
    Nat :=
  ec96553_4398_1_8 ec96553_4398_1_669

@[reducible] noncomputable def ec96553_4398_1_675 :
    Nat :=
  ec96553_4398_1_8 ec96553_4398_1_670

theorem ec96553_4398_1_676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_149 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)

theorem ec96553_4398_1_678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_149 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)

theorem ec96553_4398_1_679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) ec96553_4398_1_149 (ec96553_4398_1_646 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)

theorem ec96553_4398_1_680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)

@[reducible] noncomputable def ec96553_4398_1_682 :
    Nat :=
  Nat.add ec96553_4398_1_556 ec96553_4398_1_514

theorem ec96553_4398_1_683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_681 g)

theorem ec96553_4398_1_684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_681 g)

@[reducible] noncomputable def ec96553_4398_1_685 :
    Nat :=
  ec96553_4398_1_5 ec96553_4398_1_672

theorem ec96553_4398_1_686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_681 g)

@[reducible] noncomputable def ec96553_4398_1_687 :
    Nat :=
  ec96553_4398_1_8 ec96553_4398_1_673

theorem ec96553_4398_1_688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_681 g)

theorem ec96553_4398_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_681 g)

@[reducible] noncomputable def ec96553_4398_1_691 :
    Nat :=
  Nat.add ec96553_4398_1_499 ec96553_4398_1_584

@[reducible] noncomputable def ec96553_4398_1_692 :
    Nat :=
  Nat.add ec96553_4398_1_498 ec96553_4398_1_581

@[reducible] noncomputable def ec96553_4398_1_693 :
    Nat :=
  Nat.add ec96553_4398_1_493 ec96553_4398_1_583

@[reducible] noncomputable def ec96553_4398_1_694 :
    Nat :=
  ec96553_4398_1_5 ec96553_4398_1_682

@[reducible] noncomputable def ec96553_4398_1_695 :
    Nat :=
  Nat.add ec96553_4398_1_506 ec96553_4398_1_585

@[reducible] noncomputable def ec96553_4398_1_698 :
    Nat :=
  Nat.add ec96553_4398_1_505 ec96553_4398_1_588

@[reducible] noncomputable def ec96553_4398_1_699 :
    Nat :=
  Nat.add ec96553_4398_1_557 ec96553_4398_1_548

@[reducible] noncomputable def ec96553_4398_1_700 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 494)) ec96553_4398_1_695

@[reducible] noncomputable def ec96553_4398_1_702 :
    Nat :=
  ec96553_4398_1_8 ec96553_4398_1_699

theorem ec96553_4398_1_705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_97 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_192 (ec96553_4398_1_697 g)

theorem ec96553_4398_1_706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g) ec96553_4398_1_97 (ec96553_4398_1_697 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_189 (ec96553_4398_1_697 g)

@[reducible] noncomputable def ec96553_4398_1_707 :
    Nat :=
  Nat.add ec96553_4398_1_495 ec96553_4398_1_637

theorem ec96553_4398_1_708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_167 (ec96553_4398_1_697 g)

theorem ec96553_4398_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_97 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_198 (ec96553_4398_1_697 g)

theorem ec96553_4398_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_704 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_704 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_704 g)

theorem ec96553_4398_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_83) ec96553_4398_1_272 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_681 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec96553_4398_1_83)) (Nat.mul n ec96553_4398_1_272) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_688 g ec96553_4398_1_83 ec96553_4398_1_272

@[reducible] noncomputable def ec96553_4398_1_714 :
    Nat :=
  Nat.add ec96553_4398_1_586 ec96553_4398_1_567

@[reducible] noncomputable def ec96553_4398_1_716 :
    Nat :=
  ec96553_4398_1_5 ec96553_4398_1_714

theorem ec96553_4398_1_718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) ec96553_4398_1_90 (ec96553_4398_1_711 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)

theorem ec96553_4398_1_719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_90 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)

theorem ec96553_4398_1_720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)

theorem ec96553_4398_1_721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_90 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)

@[reducible] noncomputable def ec96553_4398_1_723 :
    Nat :=
  Nat.add ec96553_4398_1_524 ec96553_4398_1_643

theorem ec96553_4398_1_724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_722 g a)

theorem ec96553_4398_1_725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_722 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_722 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_722 g a)

theorem ec96553_4398_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_722 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_722 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_722 g a)

theorem ec96553_4398_1_727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_722 g a)

theorem ec96553_4398_1_728 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 ec96553_4398_1_46 ec96553_4398_1_400 :=
  ec96553_4398_1_530 ec96553_4398_1_46 ec96553_4398_1_35 ec96553_4398_1_400 ec96553_4398_1_527

theorem ec96553_4398_1_729 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 ec96553_4398_1_52 ec96553_4398_1_395 :=
  ec96553_4398_1_538 ec96553_4398_1_52 ec96553_4398_1_36 ec96553_4398_1_395 ec96553_4398_1_535

theorem ec96553_4398_1_730 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 ec96553_4398_1_61 ec96553_4398_1_397 :=
  ec96553_4398_1_531 ec96553_4398_1_61 ec96553_4398_1_38 ec96553_4398_1_397 ec96553_4398_1_534

@[reducible] noncomputable def ec96553_4398_1_732 :
    Nat :=
  ec96553_4398_1_8 ec96553_4398_1_723

theorem ec96553_4398_1_735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g) ec96553_4398_1_97 (ec96553_4398_1_715 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_189 (ec96553_4398_1_715 g)

theorem ec96553_4398_1_736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_167 (ec96553_4398_1_715 g)

theorem ec96553_4398_1_737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_97 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_192 (ec96553_4398_1_715 g)

theorem ec96553_4398_1_738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_97 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_198 (ec96553_4398_1_715 g)

theorem ec96553_4398_1_739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_733 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_733 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_733 g)

theorem ec96553_4398_1_740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_733 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_733 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_733 g)

theorem ec96553_4398_1_741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) ec96553_4398_1_94 (ec96553_4398_1_731 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_170 (ec96553_4398_1_731 g a)

theorem ec96553_4398_1_742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_94 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_181 (ec96553_4398_1_731 g a)

theorem ec96553_4398_1_743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_148 (ec96553_4398_1_731 g a)

theorem ec96553_4398_1_744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_94 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_147 (ec96553_4398_1_731 g a)

theorem ec96553_4398_1_746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_745 g a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_745 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_745 g a)

theorem ec96553_4398_1_748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_745 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_745 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_745 g a)

theorem ec96553_4398_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec96553_4398_1_555 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec96553_4398_1_487 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec96553_4398_1_555 g) (ec96553_4398_1_487 g) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec96553_4398_1_83 (ec96553_4398_1_487 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

@[reducible] noncomputable def ec96553_4398_1_750 :
    Nat :=
  Nat.add ec96553_4398_1_671 ec96553_4398_1_558

@[reducible] noncomputable def ec96553_4398_1_751 :
    Nat :=
  ec96553_4398_1_5 ec96553_4398_1_750

theorem ec96553_4398_1_753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g) ec96553_4398_1_23 (ec96553_4398_1_510 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g) ec96553_4398_1_23 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec96553_4398_1_510 g) (ec96553_4398_1_563 g)

theorem ec96553_4398_1_757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18996) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)

theorem ec96553_4398_1_758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_176 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)

theorem ec96553_4398_1_759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) ec96553_4398_1_176 (ec96553_4398_1_754 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)

theorem ec96553_4398_1_761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_176 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)

theorem ec96553_4398_1_762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_760 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_760 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_760 g)

theorem ec96553_4398_1_763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_760 g)

theorem ec96553_4398_1_764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_760 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_4398_1_760 g)

theorem ec96553_4398_1_765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_760 g)

theorem ec96553_4398_1_766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_760 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_760 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_760 g)

@[reducible] noncomputable def ec96553_4398_1_767 :
    Nat :=
  Nat.add ec96553_4398_1_640 ec96553_4398_1_694

theorem ec96553_4398_1_768 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 ec96553_4398_1_93 ec96553_4398_1_483 :=
  ec96553_4398_1_594 ec96553_4398_1_93 ec96553_4398_1_33 ec96553_4398_1_483 ec96553_4398_1_596

theorem ec96553_4398_1_769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_163 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)

theorem ec96553_4398_1_770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_163 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)

theorem ec96553_4398_1_771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) ec96553_4398_1_163 (ec96553_4398_1_756 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)

theorem ec96553_4398_1_773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)

theorem ec96553_4398_1_774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_772 g a)

theorem ec96553_4398_1_776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_772 g a)

theorem ec96553_4398_1_777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_772 g a)

theorem ec96553_4398_1_778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_772 g a)

theorem ec96553_4398_1_779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_772 g a)

theorem ec96553_4398_1_780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) ec96553_4398_1_62 (ec96553_4398_1_521 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_616 g ec96553_4398_1_62 (ec96553_4398_1_40 g) (ec96553_4398_1_521 g) (ec96553_4398_1_612 g)

theorem ec96553_4398_1_781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) ec96553_4398_1_55 (ec96553_4398_1_396 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_608 g ec96553_4398_1_55 (ec96553_4398_1_402 g) (ec96553_4398_1_396 g) (ec96553_4398_1_610 g)

theorem ec96553_4398_1_782 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 ec96553_4398_1_66 ec96553_4398_1_519 :=
  ec96553_4398_1_611 ec96553_4398_1_66 ec96553_4398_1_38 ec96553_4398_1_519 ec96553_4398_1_614

@[reducible] noncomputable def ec96553_4398_1_783 :
    Nat :=
  Nat.add ec96553_4398_1_685 ec96553_4398_1_687

theorem ec96553_4398_1_784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)

theorem ec96553_4398_1_785 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 ec96553_4398_1_2 ec96553_4398_1_259 :=
  ec96553_4398_1_531 ec96553_4398_1_2 ec96553_4398_1_33 ec96553_4398_1_259 ec96553_4398_1_730

theorem ec96553_4398_1_786 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 ec96553_4398_1_23 ec96553_4398_1_222 :=
  ec96553_4398_1_530 ec96553_4398_1_23 ec96553_4398_1_34 ec96553_4398_1_222 ec96553_4398_1_728

theorem ec96553_4398_1_787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_200 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)

theorem ec96553_4398_1_788 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 ec96553_4398_1_16 ec96553_4398_1_252 :=
  ec96553_4398_1_538 ec96553_4398_1_16 ec96553_4398_1_35 ec96553_4398_1_252 ec96553_4398_1_729

theorem ec96553_4398_1_789 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_200 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)

theorem ec96553_4398_1_791 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) ec96553_4398_1_200 (ec96553_4398_1_775 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)

theorem ec96553_4398_1_792 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589 ec96553_4398_1_3 ec96553_4398_1_232 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589 ec96553_4398_1_3 ec96553_4398_1_518 ec96553_4398_1_232 ec96553_4398_1_630

theorem ec96553_4398_1_793 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_790 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_790 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_790 g)

theorem ec96553_4398_1_794 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_790 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_790 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_790 g)

theorem ec96553_4398_1_795 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_790 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_790 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_790 g)

theorem ec96553_4398_1_796 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_790 g)

theorem ec96553_4398_1_797 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_790 g)

@[reducible] noncomputable def ec96553_4398_1_799 :
    Nat :=
  Nat.add ec96553_4398_1_675 ec96553_4398_1_707

theorem ec96553_4398_1_800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) ec96553_4398_1_109 (ec96553_4398_1_798 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)

theorem ec96553_4398_1_801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_109 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)

theorem ec96553_4398_1_802 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_109 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)

theorem ec96553_4398_1_803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)

@[reducible] noncomputable def ec96553_4398_1_806 :
    Nat :=
  Nat.add ec96553_4398_1_716 ec96553_4398_1_700

@[reducible] noncomputable def ec96553_4398_1_807 :
    Nat :=
  Nat.add ec96553_4398_1_674 ec96553_4398_1_732

theorem ec96553_4398_1_809 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)

theorem ec96553_4398_1_810 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_184 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)

theorem ec96553_4398_1_811 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_184 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)

theorem ec96553_4398_1_812 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) ec96553_4398_1_184 (ec96553_4398_1_805 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)

theorem ec96553_4398_1_813 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_808 g a)

theorem ec96553_4398_1_814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_808 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_808 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_808 g a)

theorem ec96553_4398_1_815 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_808 g a)

theorem ec96553_4398_1_816 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_808 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_808 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_808 g a)

theorem ec96553_4398_1_817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g) ec96553_4398_1_57 ec96553_4398_1_591 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_650 g ec96553_4398_1_57 (ec96553_4398_1_40 g) ec96553_4398_1_591 (ec96553_4398_1_658 g)

theorem ec96553_4398_1_818 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642 ec96553_4398_1_57 ec96553_4398_1_591 :=
  ec96553_4398_1_651 ec96553_4398_1_57 ec96553_4398_1_37 ec96553_4398_1_591 ec96553_4398_1_656

theorem ec96553_4398_1_820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) ec96553_4398_1_89 (ec96553_4398_1_617 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_680 g ec96553_4398_1_89 (ec96553_4398_1_40 g) (ec96553_4398_1_617 g) (ec96553_4398_1_679 g)

theorem ec96553_4398_1_821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) ec96553_4398_1_29 ec96553_4398_1_275 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_608 g ec96553_4398_1_29 (ec96553_4398_1_31 g) ec96553_4398_1_275 (ec96553_4398_1_781 g)

theorem ec96553_4398_1_822 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 ec96553_4398_1_60 ec96553_4398_1_399 :=
  ec96553_4398_1_594 ec96553_4398_1_60 ec96553_4398_1_37 ec96553_4398_1_399 ec96553_4398_1_768

@[reducible] noncomputable def ec96553_4398_1_823 :
    Nat :=
  Nat.add ec96553_4398_1_702 ec96553_4398_1_767

theorem ec96553_4398_1_824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) ec96553_4398_1_25 ec96553_4398_1_223 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_616 g ec96553_4398_1_25 (ec96553_4398_1_402 g) ec96553_4398_1_223 (ec96553_4398_1_780 g)

theorem ec96553_4398_1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 ec96553_4398_1_0 ec96553_4398_1_228 :=
  ec96553_4398_1_611 ec96553_4398_1_0 ec96553_4398_1_401 ec96553_4398_1_228 ec96553_4398_1_782

theorem ec96553_4398_1_827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g) ec96553_4398_1_49 (ec96553_4398_1_559 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_708 g ec96553_4398_1_49 (ec96553_4398_1_503 g) (ec96553_4398_1_559 g) (ec96553_4398_1_706 g)

theorem ec96553_4398_1_829 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 ec96553_4398_1_28 ec96553_4398_1_253 :=
  ec96553_4398_1_594 ec96553_4398_1_28 ec96553_4398_1_35 ec96553_4398_1_253 ec96553_4398_1_822

theorem ec96553_4398_1_830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) ec96553_4398_1_71 (ec96553_4398_1_391 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_720 g a ec96553_4398_1_71 (ec96553_4398_1_648 g) (ec96553_4398_1_391 g a) (ec96553_4398_1_718 g a)

@[reducible] noncomputable def ec96553_4398_1_832 :
    Nat :=
  Nat.add ec96553_4398_1_751 ec96553_4398_1_806

theorem ec96553_4398_1_833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g) ec96553_4398_1_49 (ec96553_4398_1_638 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_736 g ec96553_4398_1_49 (ec96553_4398_1_503 g) (ec96553_4398_1_638 g) (ec96553_4398_1_735 g)

theorem ec96553_4398_1_834 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 ec96553_4398_1_642 ec96553_4398_1_15 ec96553_4398_1_249 :=
  ec96553_4398_1_651 ec96553_4398_1_15 ec96553_4398_1_523 ec96553_4398_1_249 ec96553_4398_1_818

theorem ec96553_4398_1_835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec96553_4398_1_91 (ec96553_4398_1_641 g) ec96553_4398_1_15 ec96553_4398_1_249 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_650 g ec96553_4398_1_15 ec96553_4398_1_523 ec96553_4398_1_249 (ec96553_4398_1_817 g)

theorem ec96553_4398_1_837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) ec96553_4398_1_55 (ec96553_4398_1_396 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_743 g a ec96553_4398_1_55 (ec96553_4398_1_690 g a) (ec96553_4398_1_396 g) (ec96553_4398_1_741 g a)

@[reducible] noncomputable def ec96553_4398_1_838 :
    Nat :=
  Nat.add ec96553_4398_1_783 ec96553_4398_1_807

theorem ec96553_4398_1_839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) ec96553_4398_1_65 (ec96553_4398_1_560 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_680 g ec96553_4398_1_65 ec96553_4398_1_34 (ec96553_4398_1_560 g) (ec96553_4398_1_820 g)

theorem ec96553_4398_1_841 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_172 (nat_lit 1)) :=
  ec96553_4398_1_595 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec96553_4398_1_829

theorem ec96553_4398_1_842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)

theorem ec96553_4398_1_843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_426 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)

theorem ec96553_4398_1_845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_426 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)

theorem ec96553_4398_1_846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_426 (ec96553_4398_1_840 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)

theorem ec96553_4398_1_847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_844 g a)

theorem ec96553_4398_1_848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_4398_1_844 g a)

theorem ec96553_4398_1_849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_844 g a)

theorem ec96553_4398_1_850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_844 g a)

theorem ec96553_4398_1_851 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_844 g a)

theorem ec96553_4398_1_852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_844 g a)

theorem ec96553_4398_1_853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_844 g a)

theorem ec96553_4398_1_854 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_697 g) ec96553_4398_1_10 ec96553_4398_1_256 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_708 g ec96553_4398_1_10 (ec96553_4398_1_479 g) ec96553_4398_1_256 (ec96553_4398_1_827 g)

@[reducible] noncomputable def ec96553_4398_1_855 :
    Nat :=
  Nat.add ec96553_4398_1_799 ec96553_4398_1_823

theorem ec96553_4398_1_856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) ec96553_4398_1_102 ec96553_4398_1_590 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_757 g ec96553_4398_1_102 (ec96553_4398_1_649 g) ec96553_4398_1_590 (ec96553_4398_1_759 g)

theorem ec96553_4398_1_857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) ec96553_4398_1_14 ec96553_4398_1_225 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_720 g a ec96553_4398_1_14 (ec96553_4398_1_1 g a) ec96553_4398_1_225 (ec96553_4398_1_830 g a)

theorem ec96553_4398_1_858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) ec96553_4398_1_114 ec96553_4398_1_587 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_773 g a ec96553_4398_1_114 (ec96553_4398_1_690 g a) ec96553_4398_1_587 (ec96553_4398_1_771 g a)

theorem ec96553_4398_1_859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) ec96553_4398_1_29 ec96553_4398_1_275 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_743 g a ec96553_4398_1_29 (ec96553_4398_1_31 g) ec96553_4398_1_275 (ec96553_4398_1_837 g a)

theorem ec96553_4398_1_860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) ec96553_4398_1_96 (ec96553_4398_1_755 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_784 g ec96553_4398_1_96 ec96553_4398_1_36 (ec96553_4398_1_755 g) (ec96553_4398_1_791 g)

theorem ec96553_4398_1_861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) ec96553_4398_1_13 ec96553_4398_1_227 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_680 g ec96553_4398_1_13 (ec96553_4398_1_479 g) ec96553_4398_1_227 (ec96553_4398_1_839 g)

theorem ec96553_4398_1_862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9524) ec96553_4398_1_97 (ec96553_4398_1_715 g) ec96553_4398_1_10 ec96553_4398_1_256 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_736 g ec96553_4398_1_10 (ec96553_4398_1_561 g) ec96553_4398_1_256 (ec96553_4398_1_833 g)

theorem ec96553_4398_1_863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) ec96553_4398_1_59 (ec96553_4398_1_703 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_803 g a ec96553_4398_1_59 (ec96553_4398_1_648 g) (ec96553_4398_1_703 g a) (ec96553_4398_1_800 g a)

theorem ec96553_4398_1_864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)) ec96553_4398_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_90 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_721 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348449143727040986624274529872812932333568)) (ec96553_4398_1_857 g a)

theorem ec96553_4398_1_865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_149 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_676 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9780)) (ec96553_4398_1_861 g)

theorem ec96553_4398_1_866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) ec96553_4398_1_99 (ec96553_4398_1_717 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_809 g a ec96553_4398_1_99 (ec96553_4398_1_648 g) (ec96553_4398_1_717 g a) (ec96553_4398_1_812 g a)

theorem ec96553_4398_1_867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) ec96553_4398_1_67 ec96553_4398_1_417 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_757 g ec96553_4398_1_67 ec96553_4398_1_401 ec96553_4398_1_417 (ec96553_4398_1_856 g)

theorem ec96553_4398_1_868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) ec96553_4398_1_45 ec96553_4398_1_419 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_773 g a ec96553_4398_1_45 ec96553_4398_1_401 ec96553_4398_1_419 (ec96553_4398_1_858 g a)

@[reducible] noncomputable def ec96553_4398_1_869 :
    Nat :=
  Nat.add ec96553_4398_1_832 ec96553_4398_1_838

theorem ec96553_4398_1_870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) ec96553_4398_1_19 ec96553_4398_1_248 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_757 g ec96553_4398_1_19 ec96553_4398_1_145 ec96553_4398_1_248 (ec96553_4398_1_867 g)

theorem ec96553_4398_1_871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) ec96553_4398_1_58 (ec96553_4398_1_701 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_784 g ec96553_4398_1_58 (ec96553_4398_1_561 g) (ec96553_4398_1_701 g) (ec96553_4398_1_860 g)

theorem ec96553_4398_1_872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) ec96553_4398_1_12 (ec96553_4398_1_123 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_803 g a ec96553_4398_1_12 (ec96553_4398_1_677 g a) (ec96553_4398_1_123 g a) (ec96553_4398_1_863 g a)

theorem ec96553_4398_1_873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) ec96553_4398_1_18 ec96553_4398_1_217 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_773 g a ec96553_4398_1_18 ec96553_4398_1_145 ec96553_4398_1_217 (ec96553_4398_1_868 g a)

theorem ec96553_4398_1_874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) ec96553_4398_1_51 (ec96553_4398_1_387 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_809 g a ec96553_4398_1_51 (ec96553_4398_1_677 g a) (ec96553_4398_1_387 g a) (ec96553_4398_1_866 g a)

theorem ec96553_4398_1_875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)) ec96553_4398_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_176 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_758 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18996)) (ec96553_4398_1_870 g)

theorem ec96553_4398_1_876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)) (ec96553_4398_1_1 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_109 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_801 g a (nat_lit 1) (ec96553_4398_1_1 g a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec96553_4398_1_872 g a)

theorem ec96553_4398_1_877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)) ec96553_4398_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_163 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_769 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216724)) (ec96553_4398_1_873 g a)

theorem ec96553_4398_1_878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) ec96553_4398_1_4 ec96553_4398_1_236 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_784 g ec96553_4398_1_4 (ec96553_4398_1_649 g) ec96553_4398_1_236 (ec96553_4398_1_871 g)

theorem ec96553_4398_1_879 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) ec96553_4398_1_9 ec96553_4398_1_273 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_809 g a ec96553_4398_1_9 (ec96553_4398_1_1 g a) ec96553_4398_1_273 (ec96553_4398_1_874 g a)

theorem ec96553_4398_1_880 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_416 (ec96553_4398_1_836 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_416 ec96553_4398_1_38 (ec96553_4398_1_836 g a) (ec96553_4398_1_846 g a)

theorem ec96553_4398_1_881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_200 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_787 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10036)) (ec96553_4398_1_878 g)

theorem ec96553_4398_1_882 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)) ec96553_4398_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_184 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_811 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602400912917606811446542336)) (ec96553_4398_1_879 g a)

theorem ec96553_4398_1_888 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_403 (ec96553_4398_1_831 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_403 ec96553_4398_1_33 (ec96553_4398_1_831 g a) (ec96553_4398_1_880 g a)

theorem ec96553_4398_1_889 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_381 (ec96553_4398_1_828 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_381 ec96553_4398_1_37 (ec96553_4398_1_828 g a) (ec96553_4398_1_888 g a)

theorem ec96553_4398_1_890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)) (ec96553_4398_1_40 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_426 ec96553_4398_1_361) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_845 g a ec96553_4398_1_361 (ec96553_4398_1_40 g) (ec96553_4398_1_826 g a) (ec96553_4398_1_889 g a)

theorem ec96553_4398_1_891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_361 (ec96553_4398_1_826 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_361 (ec96553_4398_1_40 g) (ec96553_4398_1_826 g a) (ec96553_4398_1_889 g a)

theorem ec96553_4398_1_892 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_334 (ec96553_4398_1_819 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_334 (ec96553_4398_1_402 g) (ec96553_4398_1_819 g a) (ec96553_4398_1_891 g a)

theorem ec96553_4398_1_893 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_294 (ec96553_4398_1_752 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_294 (ec96553_4398_1_690 g a) (ec96553_4398_1_752 g a) (ec96553_4398_1_892 g a)

theorem ec96553_4398_1_894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_245 (ec96553_4398_1_734 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_245 (ec96553_4398_1_31 g) (ec96553_4398_1_734 g a) (ec96553_4398_1_893 g a)

theorem ec96553_4398_1_895 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_175 (ec96553_4398_1_636 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_175 ec96553_4398_1_523 (ec96553_4398_1_636 g a) (ec96553_4398_1_894 g a)

theorem ec96553_4398_1_896 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_100 ec96553_4398_1_572 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_100 (ec96553_4398_1_68 g a) ec96553_4398_1_572 (ec96553_4398_1_895 g a)

theorem ec96553_4398_1_897 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_47 ec96553_4398_1_398 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_47 ec96553_4398_1_401 ec96553_4398_1_398 (ec96553_4398_1_896 g a)

theorem ec96553_4398_1_898 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_401) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_426 ec96553_4398_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_843 g a ec96553_4398_1_47 ec96553_4398_1_401 ec96553_4398_1_398 (ec96553_4398_1_896 g a)

theorem ec96553_4398_1_899 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)) ec96553_4398_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_426 ec96553_4398_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_845 g a ec96553_4398_1_47 ec96553_4398_1_401 ec96553_4398_1_398 (ec96553_4398_1_896 g a)

theorem ec96553_4398_1_900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) ec96553_4398_1_20 ec96553_4398_1_262 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_842 g a ec96553_4398_1_20 ec96553_4398_1_35 ec96553_4398_1_262 (ec96553_4398_1_897 g a)

theorem ec96553_4398_1_901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_4398_1_31 g) (ec96553_4398_1_690 g a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_520 ec96553_4398_1_525) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_851 g a (ec96553_4398_1_31 g) (ec96553_4398_1_690 g a) ec96553_4398_1_520 ec96553_4398_1_525 (ec96553_4398_1_843 g a ec96553_4398_1_245 (ec96553_4398_1_31 g) (ec96553_4398_1_734 g a) (ec96553_4398_1_893 g a)) (ec96553_4398_1_845 g a ec96553_4398_1_294 (ec96553_4398_1_690 g a) (ec96553_4398_1_752 g a) (ec96553_4398_1_892 g a))

theorem ec96553_4398_1_902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) ec96553_4398_1_37 ec96553_4398_1_558 → @Eq.{1} Real ec96553_4398_1_37 ec96553_4398_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_671 ec96553_4398_1_558) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_848 g a ec96553_4398_1_235 ec96553_4398_1_37 ec96553_4398_1_671 ec96553_4398_1_558 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_4398_1_844 g a) ec96553_4398_1_81 ec96553_4398_1_33 ec96553_4398_1_482 ec96553_4398_1_569 (ec96553_4398_1_849 g a ec96553_4398_1_35 ec96553_4398_1_469 (nat_lit 10) (ec96553_4398_1_843 g a ec96553_4398_1_20 ec96553_4398_1_35 ec96553_4398_1_262 (ec96553_4398_1_897 g a))) (ec96553_4398_1_843 g a ec96553_4398_1_403 ec96553_4398_1_33 (ec96553_4398_1_831 g a) (ec96553_4398_1_880 g a)))

theorem ec96553_4398_1_903 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec96553_4398_1_659 (Nat.add ec96553_4398_1_447 ec96553_4398_1_456) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_4398_1_659 ec96553_4398_1_447 ec96553_4398_1_456 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_4398_1_659 ec96553_4398_1_121 ec96553_4398_1_77 ec96553_4398_1_274 ec96553_4398_1_338 (ec96553_4398_1_666 ec96553_4398_1_83 ec96553_4398_1_166 (nat_lit 2125) (ec96553_4398_1_653 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec96553_4398_1_834)) (ec96553_4398_1_664 ec96553_4398_1_37 ec96553_4398_1_314 (nat_lit 64) (ec96553_4398_1_654 ec96553_4398_1_57 ec96553_4398_1_37 ec96553_4398_1_591 ec96553_4398_1_656)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554 (Nat.add ec96553_4398_1_455 ec96553_4398_1_698) ec96553_4398_1_121 ec96553_4398_1_77 (Nat.mul (nat_lit 2125) ec96553_4398_1_219) (Nat.mul (nat_lit 64) ec96553_4398_1_346) (ec96553_4398_1_597 ec96553_4398_1_83 ec96553_4398_1_219 (nat_lit 2125) (ec96553_4398_1_593 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec96553_4398_1_829)) (ec96553_4398_1_600 ec96553_4398_1_37 ec96553_4398_1_346 (nat_lit 64) (ec96553_4398_1_595 ec96553_4398_1_60 ec96553_4398_1_37 ec96553_4398_1_399 ec96553_4398_1_768)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_599 ec96553_4398_1_455 ec96553_4398_1_698 Bool.false Bool.false (ec96553_4398_1_601 ec96553_4398_1_432 Bool.false (nat_lit 639) (ec96553_4398_1_598 ec96553_4398_1_83 ec96553_4398_1_35 ec96553_4398_1_263 ec96553_4398_1_297 ec96553_4398_1_841 (ec96553_4398_1_593 ec96553_4398_1_28 ec96553_4398_1_35 ec96553_4398_1_253 ec96553_4398_1_822) ec96553_4398_1_747)) (ec96553_4398_1_599 ec96553_4398_1_505 ec96553_4398_1_588 Bool.false Bool.false (ec96553_4398_1_598 ec96553_4398_1_130 ec96553_4398_1_79 ec96553_4398_1_316 ec96553_4398_1_382 (ec96553_4398_1_600 ec96553_4398_1_83 ec96553_4398_1_263 (nat_lit 1485) ec96553_4398_1_841) (ec96553_4398_1_597 ec96553_4398_1_33 ec96553_4398_1_364 (nat_lit 64) (ec96553_4398_1_593 ec96553_4398_1_93 ec96553_4398_1_33 ec96553_4398_1_483 ec96553_4398_1_596)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485 (Nat.add ec96553_4398_1_473 ec96553_4398_1_474) ec96553_4398_1_130 ec96553_4398_1_79 (Nat.mul (nat_lit 1485) ec96553_4398_1_195) (Nat.mul (nat_lit 64) ec96553_4398_1_266) (ec96553_4398_1_545 ec96553_4398_1_83 ec96553_4398_1_195 (nat_lit 1485) (ec96553_4398_1_528 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec96553_4398_1_785)) (ec96553_4398_1_547 ec96553_4398_1_33 ec96553_4398_1_266 (nat_lit 64) (ec96553_4398_1_532 ec96553_4398_1_2 ec96553_4398_1_33 ec96553_4398_1_259 ec96553_4398_1_730)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_4398_1_542 ec96553_4398_1_473 ec96553_4398_1_474 Bool.false Bool.false (ec96553_4398_1_549 ec96553_4398_1_452 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_4398_1_542 ec96553_4398_1_132 ec96553_4398_1_74 ec96553_4398_1_215 ec96553_4398_1_354 (ec96553_4398_1_547 ec96553_4398_1_83 ec96553_4398_1_151 (nat_lit 297) (ec96553_4398_1_532 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec96553_4398_1_785)) (ec96553_4398_1_545 ec96553_4398_1_38 ec96553_4398_1_313 (nat_lit 128) (ec96553_4398_1_528 ec96553_4398_1_61 ec96553_4398_1_38 ec96553_4398_1_397 ec96553_4398_1_534)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571 (Nat.add ec96553_4398_1_418 ec96553_4398_1_466) ec96553_4398_1_132 ec96553_4398_1_74 (Nat.mul (nat_lit 297) ec96553_4398_1_174) (Nat.mul (nat_lit 128) ec96553_4398_1_309) (ec96553_4398_1_626 ec96553_4398_1_83 ec96553_4398_1_174 (nat_lit 297) (ec96553_4398_1_613 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec96553_4398_1_825)) (ec96553_4398_1_618 ec96553_4398_1_38 ec96553_4398_1_309 (nat_lit 128) (ec96553_4398_1_604 ec96553_4398_1_66 ec96553_4398_1_38 ec96553_4398_1_519 ec96553_4398_1_614)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_4398_1_609 ec96553_4398_1_418 ec96553_4398_1_466 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_4398_1_609 ec96553_4398_1_405 Bool.false (nat_lit 593) (ec96553_4398_1_625 ec96553_4398_1_83 ec96553_4398_1_401 ec96553_4398_1_196 ec96553_4398_1_271 (ec96553_4398_1_604 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec96553_4398_1_825) (ec96553_4398_1_613 ec96553_4398_1_0 ec96553_4398_1_401 ec96553_4398_1_228 ec96553_4398_1_782) ec96553_4398_1_633)) (ec96553_4398_1_625 ec96553_4398_1_415 ec96553_4398_1_72 ec96553_4398_1_325 ec96553_4398_1_348 (ec96553_4398_1_618 ec96553_4398_1_401 ec96553_4398_1_268 (nat_lit 594) (ec96553_4398_1_604 ec96553_4398_1_0 ec96553_4398_1_401 ec96553_4398_1_228 ec96553_4398_1_782)) (ec96553_4398_1_626 ec96553_4398_1_38 ec96553_4398_1_300 (nat_lit 256) (ec96553_4398_1_613 ec96553_4398_1_66 ec96553_4398_1_38 ec96553_4398_1_519 ec96553_4398_1_614)) ec96553_4398_1_284))))) (ec96553_4398_1_549 ec96553_4398_1_445 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_4398_1_542 ec96553_4398_1_84 ec96553_4398_1_33 ec96553_4398_1_337 ec96553_4398_1_250 (ec96553_4398_1_547 ec96553_4398_1_38 ec96553_4398_1_319 (nat_lit 10) (ec96553_4398_1_532 ec96553_4398_1_61 ec96553_4398_1_38 ec96553_4398_1_397 ec96553_4398_1_534)) (ec96553_4398_1_528 ec96553_4398_1_2 ec96553_4398_1_33 ec96553_4398_1_259 ec96553_4398_1_730) ec96553_4398_1_127))))) (ec96553_4398_1_601 ec96553_4398_1_579 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_4398_1_592 ec96553_4398_1_235 ec96553_4398_1_37 ec96553_4398_1_501 ec96553_4398_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec96553_4398_1_592 ec96553_4398_1_81 ec96553_4398_1_33 ec96553_4398_1_342 ec96553_4398_1_362 (ec96553_4398_1_600 ec96553_4398_1_35 ec96553_4398_1_327 (nat_lit 10) (ec96553_4398_1_595 ec96553_4398_1_28 ec96553_4398_1_35 ec96553_4398_1_253 ec96553_4398_1_822)) (ec96553_4398_1_595 ec96553_4398_1_93 ec96553_4398_1_33 ec96553_4398_1_483 ec96553_4398_1_596)) (ec96553_4398_1_593 ec96553_4398_1_60 ec96553_4398_1_37 ec96553_4398_1_399 ec96553_4398_1_768) ec96553_4398_1_279)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_4398_1_659 ec96553_4398_1_427 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_4398_1_659 ec96553_4398_1_37 ec96553_4398_1_523 ec96553_4398_1_298 ec96553_4398_1_216 (ec96553_4398_1_653 ec96553_4398_1_57 ec96553_4398_1_37 ec96553_4398_1_591 ec96553_4398_1_656) (ec96553_4398_1_654 ec96553_4398_1_15 ec96553_4398_1_523 ec96553_4398_1_249 ec96553_4398_1_818) ec96553_4398_1_645))

theorem ec96553_4398_1_908 :
    @LE.le.{0} Real Real.instLE ec96553_4398_1_121 ec96553_4398_1_526 :=
  ec96553_4398_1_152 ec96553_4398_1_642 (Nat.add ec96553_4398_1_447 ec96553_4398_1_456) ec96553_4398_1_121 ec96553_4398_1_526 ec96553_4398_1_255 (Nat.mul (nat_lit 64) ec96553_4398_1_230) (ec96553_4398_1_664 ec96553_4398_1_83 ec96553_4398_1_162 (nat_lit 2125) (ec96553_4398_1_654 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec96553_4398_1_834)) (ec96553_4398_1_666 ec96553_4398_1_523 ec96553_4398_1_230 (nat_lit 64) (ec96553_4398_1_653 ec96553_4398_1_15 ec96553_4398_1_523 ec96553_4398_1_249 ec96553_4398_1_818)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec96553_4398_1_903

theorem ec96553_4398_1_911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_657 g) (Nat.add ec96553_4398_1_274 ec96553_4398_1_295) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_663 g ec96553_4398_1_121 ec96553_4398_1_526 ec96553_4398_1_274 ec96553_4398_1_295 (ec96553_4398_1_661 g ec96553_4398_1_83 ec96553_4398_1_166 (nat_lit 2125) (ec96553_4398_1_660 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec96553_4398_1_835 g))) (ec96553_4398_1_665 g ec96553_4398_1_523 ec96553_4398_1_216 (nat_lit 64) (ec96553_4398_1_655 g ec96553_4398_1_15 ec96553_4398_1_523 ec96553_4398_1_249 (ec96553_4398_1_817 g))) ec96553_4398_1_908

theorem ec96553_4398_1_912 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_657 g) ec96553_4398_1_459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_657 g) (Nat.add ec96553_4398_1_430 ec96553_4398_1_459) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_657 g) ec96553_4398_1_430 ec96553_4398_1_459 Bool.false Bool.false (ec96553_4398_1_911 g)

theorem ec96553_4398_1_913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real ec96553_4398_1_37 ec96553_4398_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_671 ec96553_4398_1_558) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_902 g a (ec96553_4398_1_845 g a ec96553_4398_1_381 ec96553_4398_1_37 (ec96553_4398_1_828 g a) (ec96553_4398_1_888 g a))

theorem ec96553_4398_1_914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_671 ec96553_4398_1_558) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_913 g a ec96553_4398_1_279

theorem ec96553_4398_1_915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.mul (Nat.succ (nat_lit 12671)) ec96553_4398_1_750) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_853 g a ec96553_4398_1_750 Bool.false (nat_lit 12671) (ec96553_4398_1_914 g a)

theorem ec96553_4398_1_916 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_844 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_68 g a) ec96553_4398_1_410) (Nat.add ec96553_4398_1_508 ec96553_4398_1_504) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_4398_1_844 g a) (ec96553_4398_1_68 g a) ec96553_4398_1_410 ec96553_4398_1_508 ec96553_4398_1_504 (ec96553_4398_1_845 g a ec96553_4398_1_100 (ec96553_4398_1_68 g a) ec96553_4398_1_572 (ec96553_4398_1_895 g a)) (ec96553_4398_1_852 g a ec96553_4398_1_401 ec96553_4398_1_488 (nat_lit 1) (ec96553_4398_1_899 g a))

theorem ec96553_4398_1_917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real ec96553_4398_1_35 ec96553_4398_1_401 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_491 ec96553_4398_1_465) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_848 g a ec96553_4398_1_401 ec96553_4398_1_35 ec96553_4398_1_491 ec96553_4398_1_465 (ec96553_4398_1_898 g a) (ec96553_4398_1_845 g a ec96553_4398_1_20 ec96553_4398_1_35 ec96553_4398_1_262 (ec96553_4398_1_897 g a))

theorem ec96553_4398_1_918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_491 ec96553_4398_1_465) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_917 g a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_4398_1_919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) ec96553_4398_1_806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_751 ec96553_4398_1_806) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_751 ec96553_4398_1_806 Bool.false Bool.false (ec96553_4398_1_915 g a)

theorem ec96553_4398_1_920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real ec96553_4398_1_401 ec96553_4398_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_448 ec96553_4398_1_488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_848 g a ec96553_4398_1_83 ec96553_4398_1_401 ec96553_4398_1_448 ec96553_4398_1_488 (ec96553_4398_1_843 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584560)) (ec96553_4398_1_900 g a)) (ec96553_4398_1_899 g a)

theorem ec96553_4398_1_921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_448 ec96553_4398_1_488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_920 g a ec96553_4398_1_496

theorem ec96553_4398_1_922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.mul (Nat.succ (nat_lit 126719)) ec96553_4398_1_635) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_853 g a ec96553_4398_1_635 Bool.false (nat_lit 126719) (ec96553_4398_1_918 g a)

theorem ec96553_4398_1_923 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_716 ec96553_4398_1_700) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_716 ec96553_4398_1_700 Bool.false Bool.false (ec96553_4398_1_853 g a ec96553_4398_1_714 Bool.false (nat_lit 12671) (ec96553_4398_1_848 g a ec96553_4398_1_84 ec96553_4398_1_33 ec96553_4398_1_586 ec96553_4398_1_567 (ec96553_4398_1_849 g a ec96553_4398_1_38 ec96553_4398_1_578 (nat_lit 10) (ec96553_4398_1_843 g a ec96553_4398_1_416 ec96553_4398_1_38 (ec96553_4398_1_836 g a) (ec96553_4398_1_846 g a))) (ec96553_4398_1_845 g a ec96553_4398_1_403 ec96553_4398_1_33 (ec96553_4398_1_831 g a) (ec96553_4398_1_880 g a)) ec96553_4398_1_127)) (ec96553_4398_1_853 g a ec96553_4398_1_695 Bool.false (nat_lit 494) (ec96553_4398_1_850 g a ec96553_4398_1_415 ec96553_4398_1_72 ec96553_4398_1_506 ec96553_4398_1_585 (ec96553_4398_1_849 g a ec96553_4398_1_401 ec96553_4398_1_491 (nat_lit 594) (ec96553_4398_1_898 g a)) (ec96553_4398_1_852 g a ec96553_4398_1_38 ec96553_4398_1_576 (nat_lit 256) (ec96553_4398_1_845 g a ec96553_4398_1_416 ec96553_4398_1_38 (ec96553_4398_1_836 g a) (ec96553_4398_1_846 g a))) ec96553_4398_1_284))

theorem ec96553_4398_1_924 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.mul (Nat.succ (nat_lit 420621)) ec96553_4398_1_629) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_853 g a ec96553_4398_1_629 Bool.false (nat_lit 420621) (ec96553_4398_1_921 g a)

theorem ec96553_4398_1_925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) ec96553_4398_1_694 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_640 ec96553_4398_1_694) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_640 ec96553_4398_1_694 Bool.false Bool.false (ec96553_4398_1_922 g a)

theorem ec96553_4398_1_934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_4398_1_690 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_68 g a) ec96553_4398_1_410) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_524 ec96553_4398_1_643) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_850 g a (ec96553_4398_1_690 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_68 g a) ec96553_4398_1_410) ec96553_4398_1_524 ec96553_4398_1_643 (ec96553_4398_1_843 g a ec96553_4398_1_294 (ec96553_4398_1_690 g a) (ec96553_4398_1_752 g a) (ec96553_4398_1_892 g a)) (ec96553_4398_1_916 g a)

theorem ec96553_4398_1_941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_495 ec96553_4398_1_637) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_495 ec96553_4398_1_637 Bool.true Bool.false (ec96553_4398_1_853 g a ec96553_4398_1_468 Bool.true (nat_lit 420621) (ec96553_4398_1_851 g a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_83 (nat_lit 0) ec96553_4398_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_4398_1_844 g a)) (ec96553_4398_1_845 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584560)) (ec96553_4398_1_900 g a)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec96553_4398_1_924 g a)

theorem ec96553_4398_1_943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_640 ec96553_4398_1_694) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_925 g a (ec96553_4398_1_853 g a ec96553_4398_1_682 Bool.false (nat_lit 12671) (ec96553_4398_1_848 g a ec96553_4398_1_37 ec96553_4398_1_523 ec96553_4398_1_556 ec96553_4398_1_514 (ec96553_4398_1_843 g a ec96553_4398_1_381 ec96553_4398_1_37 (ec96553_4398_1_828 g a) (ec96553_4398_1_888 g a)) (ec96553_4398_1_845 g a ec96553_4398_1_175 ec96553_4398_1_523 (ec96553_4398_1_636 g a) (ec96553_4398_1_894 g a)) ec96553_4398_1_645))

theorem ec96553_4398_1_951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_751 ec96553_4398_1_806) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_919 g a (ec96553_4398_1_923 g a)

theorem ec96553_4398_1_953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) ec96553_4398_1_838 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_832 ec96553_4398_1_838) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_832 ec96553_4398_1_838 Bool.false Bool.true (ec96553_4398_1_951 g a)

theorem ec96553_4398_1_957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_702 ec96553_4398_1_767) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_702 ec96553_4398_1_767 Bool.false Bool.false (ec96553_4398_1_853 g a ec96553_4398_1_699 Bool.false (nat_lit 127) (ec96553_4398_1_848 g a (ec96553_4398_1_80 g) (ec96553_4398_1_402 g) ec96553_4398_1_557 ec96553_4398_1_548 (ec96553_4398_1_849 g a (ec96553_4398_1_40 g) ec96553_4398_1_551 (nat_lit 100) (ec96553_4398_1_843 g a ec96553_4398_1_361 (ec96553_4398_1_40 g) (ec96553_4398_1_826 g a) (ec96553_4398_1_889 g a))) (ec96553_4398_1_845 g a ec96553_4398_1_334 (ec96553_4398_1_402 g) (ec96553_4398_1_819 g a) (ec96553_4398_1_891 g a)) (ec96553_4398_1_330 g))) (ec96553_4398_1_943 g a)

theorem ec96553_4398_1_976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) ec96553_4398_1_71 (ec96553_4398_1_391 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_830 g a

theorem ec96553_4398_1_977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_778 g a

theorem ec96553_4398_1_978 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_94 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_744 g a

theorem ec96553_4398_1_980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_440 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_440 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_440 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_451 g a

theorem ec96553_4398_1_981 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606261690728444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606261690728444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_70 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_435 g a

theorem ec96553_4398_1_984 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_90 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_719 g a

theorem ec96553_4398_1_985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_184 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_811 g a

theorem ec96553_4398_1_987 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_774 g a

theorem ec96553_4398_1_988 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)) (ec96553_4398_1_1 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_109 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_876 g a

theorem ec96553_4398_1_989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_808 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_808 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_816 g a

theorem ec96553_4398_1_991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_853 g a

theorem ec96553_4398_1_992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) ec96553_4398_1_59 (ec96553_4398_1_703 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_863 g a

theorem ec96553_4398_1_995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) ec96553_4398_1_51 (ec96553_4398_1_387 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_874 g a

theorem ec96553_4398_1_997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_776 g a

theorem ec96553_4398_1_999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) ec96553_4398_1_70 (ec96553_4398_1_385 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_436 g a

theorem ec96553_4398_1_1000 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_109 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_802 g a

theorem ec96553_4398_1_1003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) ec96553_4398_1_109 (ec96553_4398_1_798 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_800 g a

theorem ec96553_4398_1_1004 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) ec96553_4398_1_163 (ec96553_4398_1_756 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_771 g a

theorem ec96553_4398_1_1005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_815 g a

theorem ec96553_4398_1_1006 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_727 g a

theorem ec96553_4398_1_1007 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_772 g a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_779 g a

theorem ec96553_4398_1_1010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_772 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_777 g a

theorem ec96553_4398_1_1011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) ec96553_4398_1_99 (ec96553_4398_1_717 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_866 g a

theorem ec96553_4398_1_1012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_184 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_810 g a

theorem ec96553_4398_1_1013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) ec96553_4398_1_114 ec96553_4398_1_587 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_858 g a

theorem ec96553_4398_1_1014 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)) ec96553_4398_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_163 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_877 g a

theorem ec96553_4398_1_1016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) ec96553_4398_1_45 ec96553_4398_1_419 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_868 g a

theorem ec96553_4398_1_1017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_109 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_801 g a

theorem ec96553_4398_1_1018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_163 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_769 g a

theorem ec96553_4398_1_1020 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a

theorem ec96553_4398_1_1021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_722 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_4398_1_722 g a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_725 g a

theorem ec96553_4398_1_1022 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) ec96553_4398_1_11 ec96553_4398_1_231 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_644 g a

theorem ec96553_4398_1_1023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606261690728444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606261690728444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_70 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_438 g a

theorem ec96553_4398_1_1024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_94 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_742 g a

theorem ec96553_4398_1_1025 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) ec96553_4398_1_94 (ec96553_4398_1_731 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_741 g a

theorem ec96553_4398_1_1026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_4398_1_163 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_770 g a

theorem ec96553_4398_1_1028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec96553_4398_1_1 g a) (ec96553_4398_1_647 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_1 g a) (ec96553_4398_1_647 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_662 g a

theorem ec96553_4398_1_1029 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_4398_1_90 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_721 g a

theorem ec96553_4398_1_1030 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_4398_1_1001 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec96553_4398_1_1001 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) h

theorem ec96553_4398_1_1032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_4398_1_1001 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_4398_1_1001 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_4398_1_394 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g)) (ec96553_4398_1_1030 g a h)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

section
variable (p : ℕ)

lemma deg_base : Deg (wt p) (g.C * g.K) (g.base p) := by
  refine ((Deg.total g.m₀).mono g.degree).aeval (fun i ↦ Deg.X ?_)
  simp [wt]

end

theorem ec73979_1394_1_142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116) b) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_23 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116

theorem ec73979_1394_1_331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_325 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_15 (ec73979_1394_1_325 g)

theorem ec73979_1394_1_333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_324 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_15 (ec73979_1394_1_324 g)

theorem ec73979_1394_1_334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_328 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_328 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_17 (ec73979_1394_1_328 g)

theorem ec73979_1394_1_335 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_326 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_15 (ec73979_1394_1_326 g)

theorem ec73979_1394_1_362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_354 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_9 (ec73979_1394_1_354 g)

theorem ec73979_1394_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_354 g) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_354 g) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_354 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_20 (ec73979_1394_1_354 g)

theorem ec73979_1394_1_365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_354 g) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_354 g) a₂) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_26 (ec73979_1394_1_354 g)

theorem ec73979_1394_1_367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_358 g P) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec73979_1394_1_358 g P)) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ @ec73979_1394_1_33 (ec73979_1394_1_358 g P)

theorem ec73979_1394_1_385 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_258 g) ec73979_1394_1_108) (ec73979_1394_1_258 g) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_258 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_1394_1_108)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_1394_1_258 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_4 (ec73979_1394_1_258 g) ec73979_1394_1_108 (ec73979_1394_1_258 g)

theorem ec73979_1394_1_395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_383 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_383 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_17 (ec73979_1394_1_383 g)

theorem ec73979_1394_1_396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_386 g P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_386 g P) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_386 g P)

theorem ec73979_1394_1_433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_428 g P T) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_428 g P T) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_428 g P T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_20 (ec73979_1394_1_428 g P T)

theorem ec73979_1394_1_434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_428 g P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_9 (ec73979_1394_1_428 g P T)

theorem ec73979_1394_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_428 g P T) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_115 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_428 g P T) ec73979_1394_1_115) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_26 (ec73979_1394_1_428 g P T) ec73979_1394_1_115

theorem ec73979_1394_1_448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_443 g P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_443 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_443 g P T)

theorem ec73979_1394_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116) ec73979_1394_1_108) ec73979_1394_1_108) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116) ec73979_1394_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_209 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116 ec73979_1394_1_408

theorem ec73979_1394_1_464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) {b b' c : Real}, @Eq.{1} Real (ec73979_1394_1_179 g P T) (ec73979_1394_1_443 g P T) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_443 g P T) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_179 g P T) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_10 (ec73979_1394_1_179 g P T) (ec73979_1394_1_443 g P T)

theorem ec73979_1394_1_469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_468 g P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_468 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_468 g P T)

theorem ec73979_1394_1_470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_467 g P T)) (ec73979_1394_1_467 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_21 (ec73979_1394_1_467 g P T)

theorem ec73979_1394_1_471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_467 g P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_467 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_467 g P T)

theorem ec73979_1394_1_480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_479 g P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_479 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_479 g P T)

theorem ec73979_1394_1_487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116) ec73979_1394_1_108) (ec73979_1394_1_271 P)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116) (ec73979_1394_1_271 P)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_398 P (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_463 P)

theorem ec73979_1394_1_512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_260 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_34 (ec73979_1394_1_260 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 ec73979_1394_1_127 (@Eq.mpr.{0} (ec73979_1394_1_274 g (ec73979_1394_1_260 g)) (ec73979_1394_1_274 g (ec73979_1394_1_260 g)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_274 g (ec73979_1394_1_260 g)) (ec73979_1394_1_274 g (ec73979_1394_1_260 g))) (ec73979_1394_1_175 (fun (_a : Real) ↦ ec73979_1394_1_274 g (ec73979_1394_1_230 g _a)) ec73979_1394_1_215)) (@Eq.refl.{1} Real (ec73979_1394_1_260 g)))

theorem ec73979_1394_1_514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_261 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_34 (ec73979_1394_1_261 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 ec73979_1394_1_127 (@Eq.mpr.{0} (ec73979_1394_1_269 g (ec73979_1394_1_261 g)) (ec73979_1394_1_269 g (ec73979_1394_1_261 g)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_269 g (ec73979_1394_1_261 g)) (ec73979_1394_1_269 g (ec73979_1394_1_261 g))) (ec73979_1394_1_175 (fun (_a : Real) ↦ ec73979_1394_1_269 g (ec73979_1394_1_227 g _a)) ec73979_1394_1_215)) (@Eq.refl.{1} Real (ec73979_1394_1_261 g)))

theorem ec73979_1394_1_515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_41 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_267 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_34 (ec73979_1394_1_267 g) (ec73979_1394_1_41 g) ec73979_1394_1_116 ec73979_1394_1_127 (@Eq.mpr.{0} (ec73979_1394_1_277 g (ec73979_1394_1_267 g)) (ec73979_1394_1_277 g (ec73979_1394_1_267 g)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_277 g (ec73979_1394_1_267 g)) (ec73979_1394_1_277 g (ec73979_1394_1_267 g))) (ec73979_1394_1_175 (fun (_a : Real) ↦ ec73979_1394_1_277 g (ec73979_1394_1_231 g _a)) ec73979_1394_1_215)) (@Eq.refl.{1} Real (ec73979_1394_1_267 g)))

theorem ec73979_1394_1_545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_124 g P) (ec73979_1394_1_53 T)) (ec73979_1394_1_443 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_10 (ec73979_1394_1_124 g P) (ec73979_1394_1_386 g P) (ec73979_1394_1_53 T) (ec73979_1394_1_330 T) (ec73979_1394_1_443 g P T) (@ec73979_1394_1_10 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec73979_1394_1_325 g) (ec73979_1394_1_44 P) (ec73979_1394_1_329 P) (ec73979_1394_1_386 g P) (ec73979_1394_1_514 g) (ec73979_1394_1_517 P) (@ec73979_1394_1_26 (ec73979_1394_1_261 g) ec73979_1394_1_115 (ec73979_1394_1_329 P) (ec73979_1394_1_386 g P) ec73979_1394_1_115 (ec73979_1394_1_386 g P) (@ec73979_1394_1_20 (ec73979_1394_1_261 g) (ec73979_1394_1_271 P) ec73979_1394_1_115 (ec73979_1394_1_358 g P) ec73979_1394_1_115 (ec73979_1394_1_386 g P) (ec73979_1394_1_487 g P) (ec73979_1394_1_9 (ec73979_1394_1_261 g)) (ec73979_1394_1_396 g P)) (ec73979_1394_1_338 P) (ec73979_1394_1_396 g P))) (ec73979_1394_1_516 T) (@ec73979_1394_1_26 (ec73979_1394_1_358 g P) ec73979_1394_1_115 (ec73979_1394_1_330 T) (ec73979_1394_1_443 g P T) ec73979_1394_1_115 (ec73979_1394_1_443 g P T) (@ec73979_1394_1_20 (ec73979_1394_1_358 g P) (ec73979_1394_1_276 T) ec73979_1394_1_115 (ec73979_1394_1_428 g P T) ec73979_1394_1_115 (ec73979_1394_1_443 g P T) (@ec73979_1394_1_4 (ec73979_1394_1_358 g P) ec73979_1394_1_108 (ec73979_1394_1_358 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_290 P ec73979_1394_1_108 (ec73979_1394_1_271 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_209 (ec73979_1394_1_44 P) ec73979_1394_1_116 ec73979_1394_1_408))) (ec73979_1394_1_9 (ec73979_1394_1_358 g P)) (ec73979_1394_1_448 g P T)) (ec73979_1394_1_337 T) (ec73979_1394_1_448 g P T))

theorem ec73979_1394_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_443 g P T) (ec73979_1394_1_383 g)) (ec73979_1394_1_479 g P T) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_179 g P T) (ec73979_1394_1_206 g)) (ec73979_1394_1_479 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_464 g P T (ec73979_1394_1_206 g) (ec73979_1394_1_383 g) (ec73979_1394_1_479 g P T) (ec73979_1394_1_545 g P T) (@ec73979_1394_1_10 (ec73979_1394_1_182 g) (ec73979_1394_1_328 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec73979_1394_1_324 g) (ec73979_1394_1_383 g) (@ec73979_1394_1_10 ec73979_1394_1_151 (ec73979_1394_1_172 ec73979_1394_1_115) (ec73979_1394_1_41 g) (ec73979_1394_1_326 g) (ec73979_1394_1_328 g) (@ec73979_1394_1_0 ec73979_1394_1_151 (nat_lit 8) (@ec73979_1394_1_74 ec73979_1394_1_151 (nat_lit 8) (@Eq.refl.{1} Real (@ec73979_1394_1_18 (@ec73979_1394_1_38 ec73979_1394_1_84 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 6))))))) (ec73979_1394_1_515 g) (@ec73979_1394_1_26 ec73979_1394_1_119 ec73979_1394_1_115 (ec73979_1394_1_326 g) (ec73979_1394_1_328 g) ec73979_1394_1_115 (ec73979_1394_1_328 g) (@ec73979_1394_1_20 ec73979_1394_1_119 (ec73979_1394_1_267 g) ec73979_1394_1_115 (ec73979_1394_1_268 g) ec73979_1394_1_115 (ec73979_1394_1_328 g) (ec73979_1394_1_214 (ec73979_1394_1_41 g) ec73979_1394_1_116 ec73979_1394_1_414) (ec73979_1394_1_9 ec73979_1394_1_119) (ec73979_1394_1_334 g)) (ec73979_1394_1_335 g) (ec73979_1394_1_334 g))) (ec73979_1394_1_512 g) (@ec73979_1394_1_26 (ec73979_1394_1_268 g) ec73979_1394_1_115 (ec73979_1394_1_324 g) (ec73979_1394_1_383 g) ec73979_1394_1_115 (ec73979_1394_1_383 g) (@ec73979_1394_1_20 (ec73979_1394_1_268 g) (ec73979_1394_1_260 g) ec73979_1394_1_115 (ec73979_1394_1_355 g) ec73979_1394_1_115 (ec73979_1394_1_383 g) (@ec73979_1394_1_33 ec73979_1394_1_119 (ec73979_1394_1_260 g) (ec73979_1394_1_259 g) (ec73979_1394_1_41 g) ec73979_1394_1_116 (ec73979_1394_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 ec73979_1394_1_414)) (ec73979_1394_1_9 (ec73979_1394_1_268 g)) (ec73979_1394_1_395 g)) (ec73979_1394_1_333 g) (ec73979_1394_1_395 g)))

theorem ec73979_1394_1_564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec73979_1394_1_506 g P T) (ec73979_1394_1_506 g P T)) ec73979_1394_1_115 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing (ec73979_1394_1_506 g P T) (ec73979_1394_1_506 g P T) (ec73979_1394_1_125 (ec73979_1394_1_452 g P T) (ec73979_1394_1_496 g P T)) ec73979_1394_1_115 (@ec73979_1394_1_37 (ec73979_1394_1_458 g P T) (ec73979_1394_1_497 g P T) (ec73979_1394_1_452 g P T) (ec73979_1394_1_496 g P T) (@ec73979_1394_1_149 T (ec73979_1394_1_423 g P) (ec73979_1394_1_417 g P) (@ec73979_1394_1_23 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116 (ec73979_1394_1_358 g P) (ec73979_1394_1_352 g P) (@ec73979_1394_1_142 g (ec73979_1394_1_271 P) (ec73979_1394_1_264 P) (@ec73979_1394_1_153 P ec73979_1394_1_108 ec73979_1394_1_99 ec73979_1394_1_429)))) (@ec73979_1394_1_37 (ec73979_1394_1_475 g P T) (ec73979_1394_1_467 g P T) (ec73979_1394_1_474 g P T) (ec73979_1394_1_466 g P T) (@ec73979_1394_1_149 T (ec73979_1394_1_455 g P) (ec73979_1394_1_450 g P) (@ec73979_1394_1_142 g (ec73979_1394_1_426 g P) (ec73979_1394_1_419 g P) (@ec73979_1394_1_153 P (ec73979_1394_1_355 g) (ec73979_1394_1_348 g) (@ec73979_1394_1_23 (ec73979_1394_1_41 g) ec73979_1394_1_116 (ec73979_1394_1_259 g) (ec73979_1394_1_252 g) (@ec73979_1394_1_23 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 ec73979_1394_1_119 ec73979_1394_1_98 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73979_1394_1_160 ec73979_1394_1_119) (Int.negOfNat (nat_lit 8)) ec73979_1394_1_73 (@ec73979_1394_1_177 ec73979_1394_1_119 (Int.ofNat (nat_lit 8)) (Int.negOfNat (nat_lit 8)) ec73979_1394_1_167 ec73979_1394_1_194 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 8)))))))))) (@ec73979_1394_1_37 (ec73979_1394_1_456 g P T) ec73979_1394_1_115 (ec73979_1394_1_453 g P T) ec73979_1394_1_115 (@ec73979_1394_1_149 T (ec73979_1394_1_424 g P) (ec73979_1394_1_416 g P) (@ec73979_1394_1_142 g (ec73979_1394_1_359 g P) (ec73979_1394_1_353 g P) (@ec73979_1394_1_153 P (ec73979_1394_1_258 g) (ec73979_1394_1_253 g) (@ec73979_1394_1_23 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116 ec73979_1394_1_108 ec73979_1394_1_99 ec73979_1394_1_429)))) (@Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing)))) (@ec73979_1394_1_8 (ec73979_1394_1_458 g P T) (ec73979_1394_1_497 g P T) (ec73979_1394_1_452 g P T) (ec73979_1394_1_496 g P T) ec73979_1394_1_115 (@ec73979_1394_1_30 (ec73979_1394_1_423 g P) (ec73979_1394_1_417 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_30 (ec73979_1394_1_358 g P) (ec73979_1394_1_352 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116 (@ec73979_1394_1_30 (ec73979_1394_1_271 P) (ec73979_1394_1_264 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (ec73979_1394_1_169 (ec73979_1394_1_44 P) ec73979_1394_1_116 ec73979_1394_1_437)))) (@ec73979_1394_1_8 (ec73979_1394_1_475 g P T) (ec73979_1394_1_467 g P T) (ec73979_1394_1_474 g P T) (ec73979_1394_1_466 g P T) ec73979_1394_1_115 (@ec73979_1394_1_30 (ec73979_1394_1_455 g P) (ec73979_1394_1_450 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_30 (ec73979_1394_1_426 g P) (ec73979_1394_1_419 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (@ec73979_1394_1_30 (ec73979_1394_1_355 g) (ec73979_1394_1_348 g) (ec73979_1394_1_44 P) ec73979_1394_1_116 (@ec73979_1394_1_30 (ec73979_1394_1_259 g) (ec73979_1394_1_252 g) (ec73979_1394_1_41 g) ec73979_1394_1_116 (@ec73979_1394_1_30 ec73979_1394_1_119 ec73979_1394_1_98 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 (@ec73979_1394_1_85 (ec73979_1394_1_172 ec73979_1394_1_98) (nat_lit 0) (@ec73979_1394_1_161 ec73979_1394_1_119 ec73979_1394_1_98 (Int.ofNat (nat_lit 8)) (Int.negOfNat (nat_lit 8)) (Int.ofNat (nat_lit 0)) ec73979_1394_1_140 ec73979_1394_1_194 (ec73979_1394_1_87 (Int.negOfNat (nat_lit 8))) ec73979_1394_1_47))))))) (@ec73979_1394_1_8 (ec73979_1394_1_456 g P T) ec73979_1394_1_115 (ec73979_1394_1_453 g P T) ec73979_1394_1_115 ec73979_1394_1_115 (@ec73979_1394_1_30 (ec73979_1394_1_424 g P) (ec73979_1394_1_416 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_30 (ec73979_1394_1_359 g P) (ec73979_1394_1_353 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (@ec73979_1394_1_30 (ec73979_1394_1_258 g) (ec73979_1394_1_253 g) (ec73979_1394_1_44 P) ec73979_1394_1_116 (ec73979_1394_1_169 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116 ec73979_1394_1_437)))) (ec73979_1394_1_21 ec73979_1394_1_115))))

theorem ec73979_1394_1_577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_179 g P T) (ec73979_1394_1_206 g)) (ec73979_1394_1_479 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_557 g P T (@ec73979_1394_1_438 g P T (ec73979_1394_1_383 g) (ec73979_1394_1_479 g P T) ec73979_1394_1_115 (ec73979_1394_1_479 g P T) (@ec73979_1394_1_433 g P T (ec73979_1394_1_355 g) ec73979_1394_1_115 (ec73979_1394_1_475 g P T) ec73979_1394_1_115 (ec73979_1394_1_479 g P T) (@ec73979_1394_1_367 g P (ec73979_1394_1_355 g) (ec73979_1394_1_455 g P) (ec73979_1394_1_53 T) ec73979_1394_1_116 (@ec73979_1394_1_290 P (ec73979_1394_1_355 g) (ec73979_1394_1_426 g P) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 (@ec73979_1394_1_129 (ec73979_1394_1_355 g) (ec73979_1394_1_355 g) (ec73979_1394_1_44 P) ec73979_1394_1_116 (@ec73979_1394_1_135 (ec73979_1394_1_259 g) (ec73979_1394_1_259 g) (ec73979_1394_1_41 g) ec73979_1394_1_116 (@ec73979_1394_1_135 ec73979_1394_1_119 ec73979_1394_1_119 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_1394_1_173 ec73979_1394_1_119) (nat_lit 8) ec73979_1394_1_93 (@ec73979_1394_1_187 ec73979_1394_1_119 (nat_lit 1) (nat_lit 8) (nat_lit 8) ec73979_1394_1_144 ec73979_1394_1_114 ec73979_1394_1_109 ec73979_1394_1_22))))))) (ec73979_1394_1_434 g P T) (ec73979_1394_1_480 g P T)) (ec73979_1394_1_15 (ec73979_1394_1_383 g)) (ec73979_1394_1_480 g P T))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


