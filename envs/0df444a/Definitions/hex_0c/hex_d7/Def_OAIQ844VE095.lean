-- Prove2me | Definitions.hex_0c.hex_d7.Def_OAIQ844VE095
-- name    : OAIQ844VE095
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:24:17.845105+00:00
-- url     : https://prove2.me/theorems/0cd7aa93-ff7e-5ac4-bfa4-8f5a9eb453e8
-- title:
--   Definitions bundle OAIQ844VE095 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 67 declarations of OpenAI's Lean: 23 definitions, 1 instance and 43 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_51`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_61`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_365`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_371`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_374`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_482`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_514`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1397`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1399`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1408`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_426`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5909`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_27`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_35`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_53`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1451_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1451_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_179`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Transcendence_Schanuel_TensorPrice_Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE049`, `OAIQ844VE056`, `OAIQ844VE058`, `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE064`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE067` and `OAIQ844VE071` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE119` and `OAIQ844VE120`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_57.hex_d3.Def_OAIQ844VE049
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_a7.hex_0e.Def_OAIQ844VE062
import Definitions.hex_d1.hex_55.Def_OAIQ844VE063
import Definitions.hex_04.hex_31.Def_OAIQ844VE064
import Definitions.hex_38.hex_24.Def_OAIQ844VE065
import Definitions.hex_96.hex_66.Def_OAIQ844VE066
import Definitions.hex_6f.hex_c5.Def_OAIQ844VE067
import Definitions.hex_92.hex_07.Def_OAIQ844VE071

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

namespace Setup

include g

omit g in
@[reducible] noncomputable def ec27162_3608_1_51 :
    Nat :=
  ec27162_3608_1_43 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_61 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_3608_1_51

omit g in
theorem ec27162_3608_1_136 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B ec27162_3608_1_82) B Bool.false (nat_lit 1) (nat_lit 100) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right B ec27162_3608_1_82 Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec27162_3608_1_74 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

omit g in
theorem ec27162_3608_1_268 :
    ∀ (A B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) ec27162_3608_1_28 ec27162_3608_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_3608_1_28) (Nat.mul n ec27162_3608_1_104) :=
  fun (A B : Real) ↦ ec27162_3608_1_267 A B ec27162_3608_1_28 ec27162_3608_1_104

omit g in
theorem ec27162_3608_1_272 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_3608_1_90 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B) (Nat.add ec27162_3608_1_50 ec27162_3608_1_73) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_3608_1_90 B) (nat_lit 0) (ec27162_3608_1_30 ec27162_3608_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_3608_1_120 B)) (ec27162_3608_1_121 B ec27162_3608_1_0 (ec27162_3608_1_90 B) (ec27162_3608_1_27 B) (ec27162_3608_1_119 B)) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_3608_1_120 B) ec27162_3608_1_50 ec27162_3608_1_73 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_3608_1_120 B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (nat_lit 0) ec27162_3608_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_3608_1_120 B)) (ec27162_3608_1_122 B (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec27162_3608_1_203 B)) (ec27162_3608_1_78 A D κ H c B K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_3608_1_120 B) B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec27162_3608_1_90 B)) ec27162_3608_1_39 ec27162_3608_1_56 (ec27162_3608_1_121 B (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec27162_3608_1_203 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_3608_1_120 B) (ec27162_3608_1_90 B) ec27162_3608_1_44 (nat_lit 100) (ec27162_3608_1_122 B ec27162_3608_1_0 (ec27162_3608_1_90 B) (ec27162_3608_1_27 B) (ec27162_3608_1_119 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27162_3608_1_90 B) B Bool.false (nat_lit 1) (nat_lit 99) (ec27162_3608_1_136 B))))

omit g in
theorem ec27162_3608_1_283 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_20 A))) (Nat.mul (nat_lit 65536) ec27162_3608_1_152) :=
  fun (A B : Real) ↦ ec27162_3608_1_260 A B (ec27162_3608_1_20 A) ec27162_3608_1_152 (nat_lit 65536) (ec27162_3608_1_256 A B ec27162_3608_1_83 (ec27162_3608_1_20 A) (ec27162_3608_1_235 A) (ec27162_3608_1_281 A B))

omit g in
theorem ec27162_3608_1_285 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_3608_1_6 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_80) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_80 (ec27162_3608_1_6 A) (ec27162_3608_1_233 A) (ec27162_3608_1_282 A B)

omit g in
theorem ec27162_3608_1_287 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_10 A) ec27162_3608_1_40) ec27162_3608_1_185 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_20 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_10 A) ec27162_3608_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_155 ec27162_3608_1_185) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_264 A B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_20 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_10 A) ec27162_3608_1_40) ec27162_3608_1_155 ec27162_3608_1_185 (ec27162_3608_1_283 A B)

omit g in
theorem ec27162_3608_1_288 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_6 A))) (Nat.mul (nat_lit 65536) ec27162_3608_1_151) :=
  fun (A B : Real) ↦ ec27162_3608_1_260 A B (ec27162_3608_1_6 A) ec27162_3608_1_151 (nat_lit 65536) (ec27162_3608_1_285 A B)

omit g in
theorem ec27162_3608_1_292 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A ec27162_3608_1_40) ec27162_3608_1_179 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_6 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A ec27162_3608_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_153 ec27162_3608_1_179) Bool.true :=
  fun (A B : Real) ↦ ec27162_3608_1_264 A B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_3608_1_6 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A ec27162_3608_1_40) ec27162_3608_1_153 ec27162_3608_1_179 (ec27162_3608_1_288 A B)

omit g in
theorem ec27162_3608_1_298 :
    ∀ (A B : Real), @Eq.{1} Real ec27162_3608_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_3608_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_166 ec27162_3608_1_161) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_262 A B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_3608_1_15) ec27162_3608_1_16 ec27162_3608_1_166 ec27162_3608_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_3608_1_255 A B) ec27162_3608_1_15 ec27162_3608_1_166 (ec27162_3608_1_258 A B ec27162_3608_1_93 ec27162_3608_1_15 (ec27162_3608_1_247 A B) (ec27162_3608_1_276 A B))) (ec27162_3608_1_258 A B ec27162_3608_1_88 ec27162_3608_1_16 (ec27162_3608_1_243 A B) (ec27162_3608_1_278 A B))

omit g in
theorem ec27162_3608_1_299 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_166 ec27162_3608_1_161) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_298 A B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 100))

omit g in
theorem ec27162_3608_1_305 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_3608_1_207) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B ec27162_3608_1_207 Bool.false (nat_lit 1638399) (ec27162_3608_1_299 A B)

omit g in
theorem ec27162_3608_1_311 :
    ∀ (A B : Real), @Eq.{1} Real ec27162_3608_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_3608_1_32 ec27162_3608_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_165 ec27162_3608_1_211) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_263 A B ec27162_3608_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_3608_1_32 ec27162_3608_1_13) ec27162_3608_1_165 ec27162_3608_1_211 (ec27162_3608_1_256 A B ec27162_3608_1_93 ec27162_3608_1_15 (ec27162_3608_1_247 A B) (ec27162_3608_1_276 A B)) (ec27162_3608_1_266 A B ec27162_3608_1_32 ec27162_3608_1_13 ec27162_3608_1_164 ec27162_3608_1_170 (ec27162_3608_1_267 A B ec27162_3608_1_14 ec27162_3608_1_163 (nat_lit 2) (ec27162_3608_1_258 A B ec27162_3608_1_91 ec27162_3608_1_14 (ec27162_3608_1_246 A B) (ec27162_3608_1_277 A B))) (ec27162_3608_1_258 A B ec27162_3608_1_97 ec27162_3608_1_13 (ec27162_3608_1_251 A B) (ec27162_3608_1_254 A B)))

omit g in
theorem ec27162_3608_1_312 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_165 ec27162_3608_1_211) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_311 A B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit g in
theorem ec27162_3608_1_318 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_3608_1_231) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B ec27162_3608_1_231 Bool.false (nat_lit 1638399) (ec27162_3608_1_312 A B)

omit g in
theorem ec27162_3608_1_323 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_4 B) ec27162_3608_1_16)) (Nat.add ec27162_3608_1_156 ec27162_3608_1_160) :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_3608_1_255 A B) (ec27162_3608_1_4 B) ec27162_3608_1_16 ec27162_3608_1_156 ec27162_3608_1_160 (ec27162_3608_1_256 A B ec27162_3608_1_86 (ec27162_3608_1_4 B) (ec27162_3608_1_238 A) (ec27162_3608_1_280 A B)) (ec27162_3608_1_256 A B ec27162_3608_1_88 ec27162_3608_1_16 (ec27162_3608_1_243 A B) (ec27162_3608_1_278 A B))

omit g in
theorem ec27162_3608_1_328 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (ec27162_3608_1_92 B) ec27162_3608_1_158 → @Eq.{1} Real (ec27162_3608_1_92 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_4 B) ec27162_3608_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_204 ec27162_3608_1_158) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_262 A B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_4 B) ec27162_3608_1_16) (ec27162_3608_1_92 B) ec27162_3608_1_204 ec27162_3608_1_158 (ec27162_3608_1_323 A B)

omit g in
theorem ec27162_3608_1_360 :
    ∀ (A B : Real), @Eq.{1} Real (ec27162_3608_1_92 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_3608_1_4 B) ec27162_3608_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_204 ec27162_3608_1_158) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_328 A B (ec27162_3608_1_258 A B ec27162_3608_1_87 (ec27162_3608_1_92 B) (ec27162_3608_1_239 A B) (ec27162_3608_1_279 A B))

omit g in
theorem ec27162_3608_1_361 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_204 ec27162_3608_1_158) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_360 A B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_3608_1_90 B) B Bool.false (nat_lit 1) (nat_lit 100) (ec27162_3608_1_136 B) (@Eq.refl.{1} Bool Bool.true)).1 (ec27162_3608_1_78 A D κ H c B K g))

omit g in
theorem ec27162_3608_1_365 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_3608_1_227) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_265 A B ec27162_3608_1_227 Bool.false (nat_lit 1638399) (ec27162_3608_1_361 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_433 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_3608_1_90 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_272 A D κ H c B K g

end Setup

include g

/-! ## Target -/

omit g in
theorem ec27162_8072_1_126 :
    ∀ (c : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c)) :=
  fun (c : Real) ↦ (ec27162_8072_1_97 c).1

omit g in
theorem ec27162_8072_1_136 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

omit g in
@[reducible] noncomputable def ec27162_8072_1_426 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_133 B ec27162_8072_1_151

omit g in
theorem ec27162_8072_1_598 :
    ∀ (H B : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_551 H B)) :=
  fun (H B : Real) ↦ (ec27162_8072_1_560 H B).1

omit g in
theorem ec27162_8072_1_787 :
    ∀ (H B y : Real), @LT.lt.{0} Real Real.instLT (ec27162_8072_1_569 H B) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_8072_1_569 H B) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_569 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec27162_8072_1_569 H B)

omit g in
theorem ec27162_8072_1_800 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  ec27162_8072_1_766.2

omit g in
theorem ec27162_8072_1_1147 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_443 c OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec27162_8072_1_500 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_1201 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv c) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (ec27162_8072_1_97 c).2.1 (ec27162_8072_1_1147 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1397 :
    Real :=
  ec27162_8072_1_495 ec27162_8072_1_1194

omit g in
@[reducible] noncomputable def ec27162_8072_1_1399 :
    Real :=
  ec27162_8072_1_495 ec27162_8072_1_1198

omit g in
@[reducible] noncomputable def ec27162_8072_1_1408 :
    Real :=
  ec27162_8072_1_495 ec27162_8072_1_1227

omit g in
theorem ec27162_8072_1_1798 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B ec27162_8072_1_1188) B Bool.false (nat_lit 1) (nat_lit 100) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right B ec27162_8072_1_1188 Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec27162_8072_1_1155 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

omit g in
theorem ec27162_8072_1_1810 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B ec27162_8072_1_1190) B Bool.false (nat_lit 1) (nat_lit 10) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right B ec27162_8072_1_1190 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec27162_8072_1_1125 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

omit g in
theorem ec27162_8072_1_2289 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 99) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec27162_8072_1_1343 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) B)) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27162_8072_1_1343 B) B Bool.false (nat_lit 1) (nat_lit 99) (ec27162_8072_1_1798 B)

omit g in
theorem ec27162_8072_1_2293 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 9) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec27162_8072_1_1349 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) B)) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27162_8072_1_1349 B) B Bool.false (nat_lit 1) (nat_lit 9) (ec27162_8072_1_1810 B)

omit g in
theorem ec27162_8072_1_2312 :
    ∀ (B : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1343 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 100))) :=
  fun (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_8072_1_1343 B) B Bool.false (nat_lit 1) (nat_lit 100) (ec27162_8072_1_1798 B) (@Eq.refl.{1} Bool Bool.true)).1

omit g in
theorem ec27162_8072_1_2938 :
    ∀ (H B : Real), @Eq.{1} Real (ec27162_8072_1_1562 H B) (ec27162_8072_1_551 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist H (ec27162_8072_1_1400 B) B (ec27162_8072_1_1562 H B) (ec27162_8072_1_551 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale H (nat_lit 100) (ec27162_8072_1_1343 B) (ec27162_8072_1_1526 H B) (ec27162_8072_1_2899 H B)) (ec27162_8072_1_1142 H B (ec27162_8072_1_1187 H B) (ec27162_8072_1_1372 H B (ec27162_8072_1_1187 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR B (ec27162_8072_1_939 H) ec27162_8072_1_276 (ec27162_8072_1_939 H) (ec27162_8072_1_1018 H))) (ec27162_8072_1_1363 H B (ec27162_8072_1_1187 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL B ec27162_8072_1_276 (ec27162_8072_1_939 H) (ec27162_8072_1_939 H) (ec27162_8072_1_962 H)))) (ec27162_8072_1_2289 B)

omit g in
theorem ec27162_8072_1_3417 :
    ∀ (H B : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_551 H B)) :=
  fun (H B : Real) ↦ ec27162_8072_1_598 H B

omit g in
theorem ec27162_8072_1_3449 :
    ∀ (H B : Real), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_569 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_3438 H B)) :=
  fun (H B : Real) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B))) ↦ ec27162_8072_1_787 H B (ec27162_8072_1_3438 H B) (ec27162_8072_1_3448 H B h) (ec27162_8072_1_3417 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_5909 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5776 H T

/-! ## Lift -/

omit g in
theorem ec27162_10641_1_191 :
    ∀ (B J : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_10641_1_149 B J))) (ec27162_10641_1_149 B J) :=
  fun (B J : Real) ↦ (ec27162_10641_1_181 B J).2

omit g in
theorem ec27162_10641_1_272 :
    ∀ (B J : Real) (L : Nat), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_10641_1_178 B J) L)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_178 B J)))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_10641_1_178 B J) L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_178 B J) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast L) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_10641_1_178 B J) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B J : Real) (L : Nat) ↦ (ec27162_10641_1_271 B J L).2

omit g in
@[reducible] noncomputable def ec27162_10641_1_365 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec27162_10641_1_347

omit g in
@[reducible] noncomputable def ec27162_10641_1_371 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_10641_1_347

omit g in
@[reducible] noncomputable def ec27162_10641_1_374 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec27162_10641_1_347

omit g in
@[reducible] noncomputable def ec27162_10641_1_482 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_10641_1_137 ec27162_10641_1_365

omit g in
@[reducible] noncomputable def ec27162_10641_1_514 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_239 B J ec27162_10641_1_374

omit g in
theorem ec27162_10641_1_594 :
    ∀ (B J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) (ec27162_10641_1_178 B J)) :=
  fun (B J : Real) ↦ (ec27162_10641_1_357 B J).1 (ec27162_10641_1_190 B J) (ec27162_10641_1_190 B J)

omit g in
theorem ec27162_10641_1_662 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_324 K) J) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec27162_10641_1_348 K J).1 ((ec27162_10641_1_232 K).1 (ec27162_10641_1_241 H B K h)) (ec27162_10641_1_198 J hJ)

omit g in
theorem ec27162_10641_1_710 :
    ∀ (B J : Real) (L : Nat), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_366 B J L) (ec27162_10641_1_178 B J)) :=
  fun (B J : Real) (L : Nat) ↦ (ec27162_10641_1_512 B J L).1 ((ec27162_10641_1_271 B J L).1 (ec27162_10641_1_190 B J)) (ec27162_10641_1_190 B J)

omit g in
theorem ec27162_10641_1_743 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_324 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_324 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J)) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec27162_10641_1_348 K J).2.2.2.2.2.2.2.2.2.2.1 (ec27162_10641_1_662 H B K h J hJ)

omit g in
theorem ec27162_10641_1_1323 :
    ∀ (B J : Real) (L : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LT.lt.{0} Real Real.instLT (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_49 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_234 B J)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_49 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_234 B J)))))))))))))) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_325 B J L

omit g in
theorem ec27162_10641_1_1374 :
    ∀ (B J : Real) (L : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LT.lt.{0} Real Real.instLT (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_49 L) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_49 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_10641_1_234 B J) → @LE.le.{0} Real Real.instLE (ec27162_10641_1_234 B J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_49 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_234 B J)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_49 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_234 B J)))))))))))))) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1323 B J L

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

@[reducible] noncomputable def ec99356_1262_1_174 :
    Nat :=
  ec99356_1262_1_131 ec99356_1262_1_31

@[reducible] noncomputable def ec99356_1262_1_179 :
    Nat :=
  Nat.mul (nat_lit 60) ec99356_1262_1_146

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec74239_1292_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1292_1_25

@[reducible] noncomputable def ec74239_1292_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1292_1_25

@[reducible] noncomputable def ec74239_1292_1_35 :
    Nat :=
  ec74239_1292_1_27 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_42 :
    Nat :=
  ec74239_1292_1_30 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_49 :
    Nat :=
  ec74239_1292_1_30 ec74239_1292_1_1

@[reducible] noncomputable def ec74239_1292_1_52 :
    Nat :=
  Nat.mul (nat_lit 70) ec74239_1292_1_35

@[reducible] noncomputable def ec74239_1292_1_53 :
    Nat :=
  ec74239_1292_1_27 ec74239_1292_1_1

@[reducible] noncomputable def ec74239_1451_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1451_1_127

@[reducible] noncomputable def ec74239_1451_1_148 :
    Real :=
  ec74239_1451_1_45 ec74239_1451_1_128

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

open Filter Topology
open scoped Pointwise

/-! ### Changing the sites and scale -/

namespace Price

variable (p : Price K S)

instance instNonempty : Nonempty (Price K S) := ⟨0⟩

/-! ### Pointwise topology -/

end Price

/-! ### Main interface -/

/-! ### High-level API -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end


