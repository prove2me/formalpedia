-- Prove2me | Definitions.hex_32.hex_8f.Def_OAIQ844VE138
-- name    : OAIQ844VE138
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:36:02.625721+00:00
-- url     : https://prove2.me/theorems/328f2d3b-95e8-502f-a90e-81f47103727b
-- title:
--   Definitions bundle OAIQ844VE138 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 760 declarations of OpenAI's Lean: 591 definitions and 169 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_258`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_279`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_282`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_283`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_289`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_290`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_291`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_293`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_322`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_348`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_364`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_372`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_377`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_0`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_11`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_12`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_13`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_144` and 551 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE114`, `OAIQ844VE118`, `OAIQ844VE119` and `OAIQ844VE120` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE146`, `OAIQ844VE153`, `OAIQ844VE156`, `OAIQ844VE158`, `OAIQ844VE159`, `OAIQ844VE160` and `OAIQ844VE161`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_bb.hex_51.Def_OAIQ844VE114
import Definitions.hex_03.hex_27.Def_OAIQ844VE118
import Definitions.hex_17.hex_27.Def_OAIQ844VE119
import Definitions.hex_1d.hex_21.Def_OAIQ844VE120

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec27162_3608_1_307 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_3608_1_10 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_67) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_67 (ec27162_3608_1_10 A) (ec27162_3608_1_198 A) (ec27162_3608_1_303 A B)

omit g in
theorem ec27162_3608_1_314 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (ec27162_3608_1_26 A) ec27162_3608_1_134 → @Eq.{1} Real (ec27162_3608_1_26 A) (ec27162_3608_1_10 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_137 ec27162_3608_1_134) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_262 A B (ec27162_3608_1_10 A) (ec27162_3608_1_26 A) ec27162_3608_1_137 ec27162_3608_1_134 (ec27162_3608_1_307 A B)

omit g in
theorem ec27162_3608_1_315 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (ec27162_3608_1_26 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_57) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_57 (ec27162_3608_1_26 A) (ec27162_3608_1_188 A) (ec27162_3608_1_308 A B)

omit g in
theorem ec27162_3608_1_317 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_3608_1_26 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_57) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_57 (ec27162_3608_1_26 A) (ec27162_3608_1_188 A) (ec27162_3608_1_308 A B)

omit g in
theorem ec27162_3608_1_319 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_46) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_46 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_3608_1_177 A) (ec27162_3608_1_316 A B)

omit g in
theorem ec27162_3608_1_321 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_46) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_46 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_3608_1_177 A) (ec27162_3608_1_316 A B)

omit g in
theorem ec27162_3608_1_322 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (ec27162_3608_1_4 B) ec27162_3608_1_157 → @LE.le.{0} Real Real.instLE (ec27162_3608_1_26 A) (ec27162_3608_1_4 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_133 ec27162_3608_1_157) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_261 A B (ec27162_3608_1_26 A) (ec27162_3608_1_4 B) ec27162_3608_1_133 ec27162_3608_1_157 (ec27162_3608_1_317 A B)

omit g in
theorem ec27162_3608_1_324 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_33) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_33 A ec27162_3608_1_174 (ec27162_3608_1_320 A B)

omit g in
theorem ec27162_3608_1_325 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) A (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_33) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_33 A ec27162_3608_1_174 (ec27162_3608_1_320 A B)

omit g in
theorem ec27162_3608_1_327 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (ec27162_3608_1_20 A) ec27162_3608_1_154 → @Eq.{1} Real (ec27162_3608_1_20 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_124 ec27162_3608_1_154) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_262 A B (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_3608_1_20 A) ec27162_3608_1_124 ec27162_3608_1_154 (ec27162_3608_1_319 A B)

omit g in
theorem ec27162_3608_1_330 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) ec27162_3608_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_3608_1_99 ec27162_3608_1_23) :=
  fun (A B : Real) ↦ ec27162_3608_1_258 A B ec27162_3608_1_23 ec27162_3608_1_96 ec27162_3608_1_98 (ec27162_3608_1_326 A B)

omit g in
theorem ec27162_3608_1_331 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_3608_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_23) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_23 ec27162_3608_1_96 ec27162_3608_1_98 (ec27162_3608_1_326 A B)

omit g in
theorem ec27162_3608_1_332 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_3608_1_123 → @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_118 ec27162_3608_1_123) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_261 A B A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_3608_1_118 ec27162_3608_1_123 (ec27162_3608_1_324 A B)

omit g in
theorem ec27162_3608_1_333 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) ec27162_3608_1_40 ec27162_3608_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A ec27162_3608_1_40) (Nat.add ec27162_3608_1_117 ec27162_3608_1_111) :=
  fun (A B : Real) ↦ ec27162_3608_1_266 A B A ec27162_3608_1_40 ec27162_3608_1_117 ec27162_3608_1_111 (ec27162_3608_1_325 A B)

omit g in
theorem ec27162_3608_1_337 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) A ec27162_3608_1_117 → @LE.le.{0} Real Real.instLE ec27162_3608_1_96 A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_113 ec27162_3608_1_117) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_261 A B ec27162_3608_1_96 A ec27162_3608_1_113 ec27162_3608_1_117 (ec27162_3608_1_331 A B)

omit g in
theorem ec27162_3608_1_358 :
    ∀ (A B : Real), @LE.le.{0} Real Real.instLE (ec27162_3608_1_26 A) (ec27162_3608_1_4 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_133 ec27162_3608_1_157) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_322 A B (ec27162_3608_1_258 A B ec27162_3608_1_86 (ec27162_3608_1_4 B) (ec27162_3608_1_238 A) (ec27162_3608_1_280 A B))

omit g in
theorem ec27162_3608_1_359 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_133 ec27162_3608_1_157) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_358 A B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_3608_1_12 A) B (ec27162_3608_1_48 A D κ H c B K g) (ec27162_3608_1_18 A))

omit g in
theorem ec27162_3608_1_363 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_3608_1_194) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_265 A B ec27162_3608_1_194 Bool.false (nat_lit 1638399) (ec27162_3608_1_359 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_367 :
    ∀ (A B : Real), @Eq.{1} Real (ec27162_3608_1_20 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_124 ec27162_3608_1_154) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_327 A B (ec27162_3608_1_258 A B ec27162_3608_1_83 (ec27162_3608_1_20 A) (ec27162_3608_1_235 A) (ec27162_3608_1_281 A B))

omit g in
theorem ec27162_3608_1_368 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_124 ec27162_3608_1_154) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_367 A B (ec27162_3608_1_8 A).2

omit g in
theorem ec27162_3608_1_369 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec27162_3608_1_191) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B ec27162_3608_1_191 Bool.false (nat_lit 107374182399) (ec27162_3608_1_368 A B)

omit g in
theorem ec27162_3608_1_370 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) ec27162_3608_1_237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_193 ec27162_3608_1_237) (Bool.or Bool.false Bool.false) :=
  fun (A B : Real) ↦ ec27162_3608_1_259 A B ec27162_3608_1_193 ec27162_3608_1_237 Bool.false Bool.false (ec27162_3608_1_369 A B)

omit g in
theorem ec27162_3608_1_371 :
    ∀ (A B : Real), @Eq.{1} Real (ec27162_3608_1_26 A) (ec27162_3608_1_10 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_137 ec27162_3608_1_134) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_314 A B (ec27162_3608_1_315 A B)

omit g in
theorem ec27162_3608_1_372 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_137 ec27162_3608_1_134) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_371 A B (ec27162_3608_1_17 A).2

omit g in
theorem ec27162_3608_1_373 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_3608_1_189) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B ec27162_3608_1_189 Bool.false (nat_lit 1638399) (ec27162_3608_1_372 A B)

omit g in
theorem ec27162_3608_1_374 :
    ∀ (A B : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_118 ec27162_3608_1_123) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_332 A B (ec27162_3608_1_321 A B)

omit g in
theorem ec27162_3608_1_375 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_118 ec27162_3608_1_123) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_374 A B (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A)

omit g in
theorem ec27162_3608_1_377 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 107374182374)) ec27162_3608_1_184) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_265 A B ec27162_3608_1_184 Bool.false (nat_lit 107374182374) (ec27162_3608_1_375 A B)

omit g in
theorem ec27162_3608_1_378 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_214 ec27162_3608_1_196) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_259 A B ec27162_3608_1_214 ec27162_3608_1_196 Bool.false Bool.false (ec27162_3608_1_265 A B ec27162_3608_1_213 Bool.false (nat_lit 1638399) (ec27162_3608_1_263 A B ec27162_3608_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_3608_1_11) ec27162_3608_1_173 ec27162_3608_1_171 (ec27162_3608_1_256 A B ec27162_3608_1_97 ec27162_3608_1_13 (ec27162_3608_1_251 A B) (ec27162_3608_1_254 A B)) (ec27162_3608_1_267 A B ec27162_3608_1_11 ec27162_3608_1_167 (nat_lit 2) (ec27162_3608_1_258 A B ec27162_3608_1_94 ec27162_3608_1_11 (ec27162_3608_1_250 A B) (ec27162_3608_1_275 A B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))) (ec27162_3608_1_363 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_380 :
    ∀ (A B : Real), @LE.le.{0} Real Real.instLE ec27162_3608_1_96 A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_113 ec27162_3608_1_117) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_337 A B (ec27162_3608_1_325 A B)

omit g in
theorem ec27162_3608_1_381 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_113 ec27162_3608_1_117) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_380 A B (ec27162_3608_1_52 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_383 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.mul (Nat.succ (nat_lit 107374182349)) ec27162_3608_1_182) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_265 A B ec27162_3608_1_182 Bool.false (nat_lit 107374182349) (ec27162_3608_1_381 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_384 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) ec27162_3608_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_183 ec27162_3608_1_187) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_259 A B ec27162_3608_1_183 ec27162_3608_1_187 Bool.false Bool.false (ec27162_3608_1_383 A D κ H c B K g)

omit g in
theorem ec27162_3608_1_415 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_183 ec27162_3608_1_187) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_3608_1_384 A D κ H c B K g (ec27162_3608_1_377 A B)

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

@[reducible] noncomputable def ec26791_1024_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1024_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_1024_1_8 ec26791_1024_1_211 ec26791_1024_1_142

@[reducible] noncomputable def ec26791_1024_1_258 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4515840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) ec26791_1024_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4515840) ec26791_1024_1_6 (ec26791_1024_1_213 g) ec26791_1024_1_139

theorem ec26791_1024_1_260 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 ec26791_1024_1_45 ec26791_1024_1_246 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246

theorem ec26791_1024_1_261 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246

@[reducible] noncomputable def ec26791_1024_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248

theorem ec26791_1024_1_264 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 ec26791_1024_1_46 ec26791_1024_1_248 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248

theorem ec26791_1024_1_265 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248

@[reducible] noncomputable def ec26791_1024_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246

theorem ec26791_1024_1_267 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246

theorem ec26791_1024_1_268 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248

theorem ec26791_1024_1_269 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248

theorem ec26791_1024_1_270 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246

theorem ec26791_1024_1_272 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_266

theorem ec26791_1024_1_273 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_263 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_263 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_263

theorem ec26791_1024_1_274 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_263

theorem ec26791_1024_1_275 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_266 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_266

theorem ec26791_1024_1_276 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_266 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_266 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_266

theorem ec26791_1024_1_277 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_263 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_263

@[reducible] noncomputable def ec26791_1024_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1024_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_1024_1_54 ec26791_1024_1_16 ec26791_1024_1_247

@[reducible] noncomputable def ec26791_1024_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1024_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_1024_1_47 ec26791_1024_1_16 ec26791_1024_1_245

@[reducible] noncomputable def ec26791_1024_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1024_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_1024_1_26 ec26791_1024_1_14 ec26791_1024_1_257

@[reducible] noncomputable def ec26791_1024_1_282 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1024_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_1024_1_25 ec26791_1024_1_14 ec26791_1024_1_256

@[reducible] noncomputable def ec26791_1024_1_283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4515840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) ec26791_1024_1_24) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4515840) ec26791_1024_1_24 (ec26791_1024_1_15 g) (ec26791_1024_1_258 g)

@[reducible] noncomputable def ec26791_1024_1_287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_1024_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_1024_1_4 ec26791_1024_1_254 ec26791_1024_1_124

@[reducible] noncomputable def ec26791_1024_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_10) :=
  ec26791_1024_1_22 ec26791_1024_1_259 ec26791_1024_1_134

@[reducible] noncomputable def ec26791_1024_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_7) :=
  ec26791_1024_1_18 ec26791_1024_1_259 ec26791_1024_1_113

@[reducible] noncomputable def ec26791_1024_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279

theorem ec26791_1024_1_292 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278

@[reducible] noncomputable def ec26791_1024_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278

theorem ec26791_1024_1_294 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278

theorem ec26791_1024_1_295 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279

theorem ec26791_1024_1_296 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279

theorem ec26791_1024_1_297 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279

theorem ec26791_1024_1_298 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 ec26791_1024_1_81 ec26791_1024_1_279 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279

theorem ec26791_1024_1_299 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 ec26791_1024_1_95 ec26791_1024_1_278 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278

theorem ec26791_1024_1_300 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278

theorem ec26791_1024_1_301 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_291 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_291 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_291 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_291

theorem ec26791_1024_1_302 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_291 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_291 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_291

theorem ec26791_1024_1_303 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_293 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_293 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_293 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_293

theorem ec26791_1024_1_304 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_293

theorem ec26791_1024_1_306 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_291 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_291

theorem ec26791_1024_1_307 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_293 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_293

theorem ec26791_1024_1_308 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_293 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_293 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_293

theorem ec26791_1024_1_309 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_291

theorem ec26791_1024_1_310 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_291 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_291 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_291

theorem ec26791_1024_1_311 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_293 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_293 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_293

theorem ec26791_1024_1_313 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282

theorem ec26791_1024_1_314 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4515840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4515840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_50 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)

theorem ec26791_1024_1_315 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281

theorem ec26791_1024_1_316 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 ec26791_1024_1_49 ec26791_1024_1_282 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282

theorem ec26791_1024_1_317 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281

theorem ec26791_1024_1_318 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281

theorem ec26791_1024_1_319 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282

theorem ec26791_1024_1_320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4515840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4515840) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)

theorem ec26791_1024_1_321 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 ec26791_1024_1_48 ec26791_1024_1_281 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281

@[reducible] noncomputable def ec26791_1024_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281

theorem ec26791_1024_1_323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) ec26791_1024_1_50 (ec26791_1024_1_283 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)

theorem ec26791_1024_1_324 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282

@[reducible] noncomputable def ec26791_1024_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)

theorem ec26791_1024_1_326 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4515840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4515840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4515840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_50 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)

@[reducible] noncomputable def ec26791_1024_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282

theorem ec26791_1024_1_328 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_327 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_327 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_327

theorem ec26791_1024_1_329 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_322 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_322

theorem ec26791_1024_1_330 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_327 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_327

theorem ec26791_1024_1_331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1024_1_325 g)

theorem ec26791_1024_1_332 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_322 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_322 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_322

theorem ec26791_1024_1_333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1024_1_325 g)

theorem ec26791_1024_1_334 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_327

theorem ec26791_1024_1_335 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_325 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_325 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1024_1_325 g)

theorem ec26791_1024_1_336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_325 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_325 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_1024_1_325 g)

theorem ec26791_1024_1_337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_325 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_325 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1024_1_325 g)

theorem ec26791_1024_1_338 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_322

theorem ec26791_1024_1_340 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287 ec26791_1024_1_21 ec26791_1024_1_287 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287

theorem ec26791_1024_1_341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287

theorem ec26791_1024_1_342 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287

@[reducible] noncomputable def ec26791_1024_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287

@[reducible] noncomputable def ec26791_1024_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_27) :=
  ec26791_1024_1_51 ec26791_1024_1_17 ec26791_1024_1_290

@[reducible] noncomputable def ec26791_1024_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_30) :=
  ec26791_1024_1_56 ec26791_1024_1_17 ec26791_1024_1_289

@[reducible] noncomputable def ec26791_1024_1_348 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_30) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_56 ec26791_1024_1_259 (ec26791_1024_1_209 g)

theorem ec26791_1024_1_350 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 ec26791_1024_1_52 ec26791_1024_1_346 :=
  ec26791_1024_1_92 ec26791_1024_1_346

theorem ec26791_1024_1_351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_89 (ec26791_1024_1_348 g)

theorem ec26791_1024_1_352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_96 (ec26791_1024_1_348 g)

theorem ec26791_1024_1_353 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_55 d) :=
  ec26791_1024_1_96 ec26791_1024_1_347

@[reducible] noncomputable def ec26791_1024_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_1024_1_99 ec26791_1024_1_346

@[reducible] noncomputable def ec26791_1024_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_1024_1_85 ec26791_1024_1_347

theorem ec26791_1024_1_356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_78 (ec26791_1024_1_348 g)

theorem ec26791_1024_1_357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g) ec26791_1024_1_55 (ec26791_1024_1_348 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_106 (ec26791_1024_1_348 g)

theorem ec26791_1024_1_358 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347 d t :=
  ec26791_1024_1_89 ec26791_1024_1_347

theorem ec26791_1024_1_359 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_52 d) :=
  ec26791_1024_1_84 ec26791_1024_1_346

theorem ec26791_1024_1_360 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_55 d) :=
  ec26791_1024_1_78 ec26791_1024_1_347

theorem ec26791_1024_1_361 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347 ec26791_1024_1_55 ec26791_1024_1_347 :=
  ec26791_1024_1_106 ec26791_1024_1_347

theorem ec26791_1024_1_362 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_52 d) :=
  ec26791_1024_1_80 ec26791_1024_1_346

theorem ec26791_1024_1_363 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 d t :=
  ec26791_1024_1_98 ec26791_1024_1_346

@[reducible] noncomputable def ec26791_1024_1_364 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_85 (ec26791_1024_1_348 g)

theorem ec26791_1024_1_365 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_354 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_354

theorem ec26791_1024_1_366 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_354

theorem ec26791_1024_1_367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_364 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_364 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_364 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1024_1_364 g)

theorem ec26791_1024_1_368 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_355 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1024_1_355

theorem ec26791_1024_1_369 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1024_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_355

theorem ec26791_1024_1_370 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_364 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_364 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1024_1_364 g)

theorem ec26791_1024_1_371 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_364 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_364 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1024_1_364 g)

@[reducible] noncomputable def ec26791_1024_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_27) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_51 ec26791_1024_1_259 (ec26791_1024_1_255 g)

theorem ec26791_1024_1_375 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) ec26791_1024_1_52 (ec26791_1024_1_372 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_92 (ec26791_1024_1_372 g)

theorem ec26791_1024_1_376 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_52 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_84 (ec26791_1024_1_372 g)

@[reducible] noncomputable def ec26791_1024_1_377 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_99 (ec26791_1024_1_372 g)

theorem ec26791_1024_1_378 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_98 (ec26791_1024_1_372 g)

theorem ec26791_1024_1_379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_52 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_80 (ec26791_1024_1_372 g)

theorem ec26791_1024_1_380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_377 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_377 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1024_1_377 g)

theorem ec26791_1024_1_381 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_377 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1024_1_377 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1024_1_377 g)

theorem ec26791_1024_1_382 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 ec26791_1024_1_19 ec26791_1024_1_210 :=
  ec26791_1024_1_268 ec26791_1024_1_19 ec26791_1024_1_14 ec26791_1024_1_210 ec26791_1024_1_264

theorem ec26791_1024_1_383 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 ec26791_1024_1_28 ec26791_1024_1_206 :=
  ec26791_1024_1_270 ec26791_1024_1_28 ec26791_1024_1_14 ec26791_1024_1_206 ec26791_1024_1_260

theorem ec26791_1024_1_384 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 ec26791_1024_1_47 ec26791_1024_1_245 :=
  ec26791_1024_1_297 ec26791_1024_1_47 ec26791_1024_1_16 ec26791_1024_1_245 ec26791_1024_1_298

theorem ec26791_1024_1_385 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 ec26791_1024_1_54 ec26791_1024_1_247 :=
  ec26791_1024_1_300 ec26791_1024_1_54 ec26791_1024_1_16 ec26791_1024_1_247 ec26791_1024_1_299

theorem ec26791_1024_1_386 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) ec26791_1024_1_24 (ec26791_1024_1_258 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_320 g ec26791_1024_1_24 (ec26791_1024_1_15 g) (ec26791_1024_1_258 g) (ec26791_1024_1_323 g)

theorem ec26791_1024_1_387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 ec26791_1024_1_26 ec26791_1024_1_257 :=
  ec26791_1024_1_317 ec26791_1024_1_26 ec26791_1024_1_14 ec26791_1024_1_257 ec26791_1024_1_321

theorem ec26791_1024_1_388 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 ec26791_1024_1_25 ec26791_1024_1_256 :=
  ec26791_1024_1_313 ec26791_1024_1_25 ec26791_1024_1_14 ec26791_1024_1_256 ec26791_1024_1_316

theorem ec26791_1024_1_389 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 ec26791_1024_1_1 ec26791_1024_1_131 :=
  ec26791_1024_1_270 ec26791_1024_1_1 ec26791_1024_1_16 ec26791_1024_1_131 ec26791_1024_1_383

theorem ec26791_1024_1_390 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 ec26791_1024_1_2 ec26791_1024_1_114 :=
  ec26791_1024_1_268 ec26791_1024_1_2 ec26791_1024_1_16 ec26791_1024_1_114 ec26791_1024_1_382

theorem ec26791_1024_1_391 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287 ec26791_1024_1_4 ec26791_1024_1_124 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287 ec26791_1024_1_4 ec26791_1024_1_254 ec26791_1024_1_124 ec26791_1024_1_340

theorem ec26791_1024_1_392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g) ec26791_1024_1_30 (ec26791_1024_1_209 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_351 g ec26791_1024_1_30 ec26791_1024_1_259 (ec26791_1024_1_209 g) (ec26791_1024_1_357 g)

theorem ec26791_1024_1_393 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347 ec26791_1024_1_30 ec26791_1024_1_289 :=
  ec26791_1024_1_358 ec26791_1024_1_30 ec26791_1024_1_17 ec26791_1024_1_289 ec26791_1024_1_361

theorem ec26791_1024_1_394 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 ec26791_1024_1_27 ec26791_1024_1_290 :=
  ec26791_1024_1_363 ec26791_1024_1_27 ec26791_1024_1_17 ec26791_1024_1_290 ec26791_1024_1_350

theorem ec26791_1024_1_395 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 ec26791_1024_1_31 ec26791_1024_1_208 :=
  ec26791_1024_1_300 ec26791_1024_1_31 ec26791_1024_1_13 ec26791_1024_1_208 ec26791_1024_1_385

theorem ec26791_1024_1_396 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 ec26791_1024_1_29 ec26791_1024_1_207 :=
  ec26791_1024_1_297 ec26791_1024_1_29 ec26791_1024_1_13 ec26791_1024_1_207 ec26791_1024_1_384

theorem ec26791_1024_1_397 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 ec26791_1024_1_8 ec26791_1024_1_142 :=
  ec26791_1024_1_317 ec26791_1024_1_8 ec26791_1024_1_211 ec26791_1024_1_142 ec26791_1024_1_387

theorem ec26791_1024_1_398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) ec26791_1024_1_6 ec26791_1024_1_139 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_320 g ec26791_1024_1_6 (ec26791_1024_1_213 g) ec26791_1024_1_139 (ec26791_1024_1_386 g)

theorem ec26791_1024_1_399 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 ec26791_1024_1_12 ec26791_1024_1_121 :=
  ec26791_1024_1_313 ec26791_1024_1_12 ec26791_1024_1_211 ec26791_1024_1_121 ec26791_1024_1_388

theorem ec26791_1024_1_400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) ec26791_1024_1_27 (ec26791_1024_1_255 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_378 g ec26791_1024_1_27 ec26791_1024_1_259 (ec26791_1024_1_255 g) (ec26791_1024_1_375 g)

theorem ec26791_1024_1_401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 (ec26791_1024_1_348 g) ec26791_1024_1_10 ec26791_1024_1_134 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_351 g ec26791_1024_1_10 (ec26791_1024_1_15 g) ec26791_1024_1_134 (ec26791_1024_1_392 g)

theorem ec26791_1024_1_402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 ec26791_1024_1_0 ec26791_1024_1_136 :=
  ec26791_1024_1_297 ec26791_1024_1_0 ec26791_1024_1_17 ec26791_1024_1_136 ec26791_1024_1_396

theorem ec26791_1024_1_403 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 ec26791_1024_1_11 ec26791_1024_1_127 :=
  ec26791_1024_1_300 ec26791_1024_1_11 ec26791_1024_1_17 ec26791_1024_1_127 ec26791_1024_1_395

theorem ec26791_1024_1_404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g)) ec26791_1024_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_50 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_314 g (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4515840)) (ec26791_1024_1_398 g)

theorem ec26791_1024_1_405 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1024_1_55 ec26791_1024_1_347 ec26791_1024_1_10 ec26791_1024_1_134 :=
  ec26791_1024_1_358 ec26791_1024_1_10 ec26791_1024_1_259 ec26791_1024_1_134 ec26791_1024_1_393

theorem ec26791_1024_1_406 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 ec26791_1024_1_7 ec26791_1024_1_113 :=
  ec26791_1024_1_363 ec26791_1024_1_7 ec26791_1024_1_259 ec26791_1024_1_113 ec26791_1024_1_394

theorem ec26791_1024_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279) ec26791_1024_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1024_1_81 (nat_lit 1)) :=
  ec26791_1024_1_295 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_1024_1_402

theorem ec26791_1024_1_408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_1024_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1024_1_95 (nat_lit 1)) :=
  ec26791_1024_1_292 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_1024_1_403

theorem ec26791_1024_1_409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) ec26791_1024_1_7 ec26791_1024_1_113 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_378 g ec26791_1024_1_7 (ec26791_1024_1_213 g) ec26791_1024_1_113 (ec26791_1024_1_400 g)

theorem ec26791_1024_1_410 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1024_1_254 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_1024_1_21 ec26791_1024_1_287 (Nat.add ec26791_1024_1_152 ec26791_1024_1_203) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1024_1_254 (nat_lit 0) (ec26791_1024_1_33 ec26791_1024_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_1024_1_343) (ec26791_1024_1_341 ec26791_1024_1_4 ec26791_1024_1_254 ec26791_1024_1_124 ec26791_1024_1_340) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_343 ec26791_1024_1_152 ec26791_1024_1_203 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_343 ec26791_1024_1_83 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_1024_1_343 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1024_1_38 (nat_lit 0) ec26791_1024_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_1024_1_343) (ec26791_1024_1_342 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_1024_1_391) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1024_1_343 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_1024_1_38) ec26791_1024_1_254 ec26791_1024_1_82 ec26791_1024_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1024_1_343 ec26791_1024_1_38 ec26791_1024_1_53 (nat_lit 10000000000) (ec26791_1024_1_341 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_1024_1_391)) (ec26791_1024_1_342 ec26791_1024_1_4 ec26791_1024_1_254 ec26791_1024_1_124 ec26791_1024_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_1024_1_254 ec26791_1024_1_38 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_1024_1_236)))

theorem ec26791_1024_1_411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_354 (Nat.add ec26791_1024_1_226 ec26791_1024_1_232) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_354 ec26791_1024_1_226 ec26791_1024_1_232 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_354 ec26791_1024_1_36 ec26791_1024_1_57 ec26791_1024_1_193 ec26791_1024_1_147 (ec26791_1024_1_366 ec26791_1024_1_17 ec26791_1024_1_157 (nat_lit 128) (ec26791_1024_1_362 ec26791_1024_1_27 ec26791_1024_1_17 ec26791_1024_1_290 ec26791_1024_1_350)) (ec26791_1024_1_365 ec26791_1024_1_38 ec26791_1024_1_103 (nat_lit 4255) (ec26791_1024_1_359 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_1024_1_406)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 23164) ec26791_1024_1_81 ec26791_1024_1_279 (Nat.add ec26791_1024_1_244 ec26791_1024_1_373) ec26791_1024_1_36 ec26791_1024_1_57 (Nat.mul (nat_lit 128) ec26791_1024_1_168) (Nat.mul (nat_lit 4255) ec26791_1024_1_123) (ec26791_1024_1_306 ec26791_1024_1_17 ec26791_1024_1_168 (nat_lit 128) (ec26791_1024_1_295 ec26791_1024_1_0 ec26791_1024_1_17 ec26791_1024_1_136 ec26791_1024_1_396)) (ec26791_1024_1_309 ec26791_1024_1_38 ec26791_1024_1_123 (nat_lit 4255) (ec26791_1024_1_296 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_1024_1_402)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_1024_1_301 ec26791_1024_1_244 ec26791_1024_1_373 Bool.false Bool.false (ec26791_1024_1_310 ec26791_1024_1_230 Bool.false (nat_lit 1279) (ec26791_1024_1_302 ec26791_1024_1_13 ec26791_1024_1_38 ec26791_1024_1_190 ec26791_1024_1_141 (ec26791_1024_1_296 ec26791_1024_1_29 ec26791_1024_1_13 ec26791_1024_1_207 ec26791_1024_1_384) ec26791_1024_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_1024_1_13 ec26791_1024_1_211 ec26791_1024_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_1024_1_13 ec26791_1024_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)) ec26791_1024_1_344))) (ec26791_1024_1_301 ec26791_1024_1_251 ec26791_1024_1_286 Bool.false Bool.false (ec26791_1024_1_302 ec26791_1024_1_42 ec26791_1024_1_58 ec26791_1024_1_201 ec26791_1024_1_171 (ec26791_1024_1_309 ec26791_1024_1_16 ec26791_1024_1_198 (nat_lit 128) (ec26791_1024_1_296 ec26791_1024_1_47 ec26791_1024_1_16 ec26791_1024_1_245 ec26791_1024_1_298)) (ec26791_1024_1_306 ec26791_1024_1_38 ec26791_1024_1_141 (nat_lit 2975) ec26791_1024_1_407) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 35064) ec26791_1024_1_45 ec26791_1024_1_246 (Nat.add ec26791_1024_1_239 ec26791_1024_1_241) ec26791_1024_1_42 ec26791_1024_1_58 (Nat.mul (nat_lit 128) ec26791_1024_1_149) (Nat.mul (nat_lit 2975) ec26791_1024_1_107) (ec26791_1024_1_275 ec26791_1024_1_16 ec26791_1024_1_149 (nat_lit 128) (ec26791_1024_1_261 ec26791_1024_1_1 ec26791_1024_1_16 ec26791_1024_1_131 ec26791_1024_1_383)) (ec26791_1024_1_272 ec26791_1024_1_38 ec26791_1024_1_107 (nat_lit 2975) (ec26791_1024_1_267 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_1024_1_389)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_266 ec26791_1024_1_239 ec26791_1024_1_241 Bool.false Bool.false (ec26791_1024_1_276 ec26791_1024_1_229 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_266 ec26791_1024_1_43 ec26791_1024_1_73 ec26791_1024_1_182 ec26791_1024_1_120 (ec26791_1024_1_272 ec26791_1024_1_14 ec26791_1024_1_179 (nat_lit 256) (ec26791_1024_1_267 ec26791_1024_1_28 ec26791_1024_1_14 ec26791_1024_1_206 ec26791_1024_1_260)) (ec26791_1024_1_275 ec26791_1024_1_38 ec26791_1024_1_79 (nat_lit 595) (ec26791_1024_1_261 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_1024_1_389)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5784) ec26791_1024_1_48 ec26791_1024_1_281 (Nat.add ec26791_1024_1_217 ec26791_1024_1_234) ec26791_1024_1_43 ec26791_1024_1_73 (Nat.mul (nat_lit 256) ec26791_1024_1_170) (Nat.mul (nat_lit 595) ec26791_1024_1_86) (ec26791_1024_1_329 ec26791_1024_1_14 ec26791_1024_1_170 (nat_lit 256) (ec26791_1024_1_318 ec26791_1024_1_26 ec26791_1024_1_14 ec26791_1024_1_257 ec26791_1024_1_321)) (ec26791_1024_1_338 ec26791_1024_1_38 ec26791_1024_1_86 (nat_lit 595) (ec26791_1024_1_315 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_1024_1_397)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_322 ec26791_1024_1_217 ec26791_1024_1_234 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_322 ec26791_1024_1_212 Bool.false (nat_lit 594) (ec26791_1024_1_332 ec26791_1024_1_211 ec26791_1024_1_38 ec26791_1024_1_135 ec26791_1024_1_94 (ec26791_1024_1_315 ec26791_1024_1_8 ec26791_1024_1_211 ec26791_1024_1_142 ec26791_1024_1_387) (ec26791_1024_1_318 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_1024_1_397) ec26791_1024_1_344)) (ec26791_1024_1_332 ec26791_1024_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_1024_1_211) ec26791_1024_1_183 ec26791_1024_1_156 (ec26791_1024_1_338 ec26791_1024_1_14 ec26791_1024_1_169 (nat_lit 256) (ec26791_1024_1_315 ec26791_1024_1_26 ec26791_1024_1_14 ec26791_1024_1_257 ec26791_1024_1_321)) (ec26791_1024_1_329 ec26791_1024_1_211 ec26791_1024_1_115 (nat_lit 595) (ec26791_1024_1_318 ec26791_1024_1_8 ec26791_1024_1_211 ec26791_1024_1_142 ec26791_1024_1_387)) ec26791_1024_1_150.2))))) (ec26791_1024_1_276 ec26791_1024_1_224 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_1024_1_266 ec26791_1024_1_16 ec26791_1024_1_32 ec26791_1024_1_138 ec26791_1024_1_186 (ec26791_1024_1_267 ec26791_1024_1_1 ec26791_1024_1_16 ec26791_1024_1_131 ec26791_1024_1_383) (ec26791_1024_1_275 ec26791_1024_1_14 ec26791_1024_1_160 (nat_lit 10) (ec26791_1024_1_261 ec26791_1024_1_28 ec26791_1024_1_14 ec26791_1024_1_206 ec26791_1024_1_260)) ec26791_1024_1_70))))) (ec26791_1024_1_310 ec26791_1024_1_285 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_1024_1_291 ec26791_1024_1_17 ec26791_1024_1_144 ec26791_1024_1_174 ec26791_1024_1_253 (ec26791_1024_1_296 ec26791_1024_1_0 ec26791_1024_1_17 ec26791_1024_1_136 ec26791_1024_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec26791_1024_1_291 ec26791_1024_1_40 ec26791_1024_1_16 ec26791_1024_1_199 ec26791_1024_1_196 (ec26791_1024_1_306 ec26791_1024_1_13 ec26791_1024_1_184 (nat_lit 10) (ec26791_1024_1_295 ec26791_1024_1_29 ec26791_1024_1_13 ec26791_1024_1_207 ec26791_1024_1_384)) (ec26791_1024_1_295 ec26791_1024_1_47 ec26791_1024_1_16 ec26791_1024_1_245 ec26791_1024_1_298)) ec26791_1024_1_153)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_354 ec26791_1024_1_220 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_1024_1_354 ec26791_1024_1_259 ec26791_1024_1_17 ec26791_1024_1_130 ec26791_1024_1_178 (ec26791_1024_1_362 ec26791_1024_1_7 ec26791_1024_1_259 ec26791_1024_1_113 ec26791_1024_1_394) (ec26791_1024_1_359 ec26791_1024_1_27 ec26791_1024_1_17 ec26791_1024_1_290 ec26791_1024_1_350) ec26791_1024_1_349))

theorem ec26791_1024_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1024_1_355 (Nat.add ec26791_1024_1_225 ec26791_1024_1_231) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_355 ec26791_1024_1_225 ec26791_1024_1_231 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_355 ec26791_1024_1_67 ec26791_1024_1_41 ec26791_1024_1_148 ec26791_1024_1_191 (ec26791_1024_1_369 ec26791_1024_1_38 ec26791_1024_1_91 (nat_lit 2125) (ec26791_1024_1_360 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_1024_1_405)) (ec26791_1024_1_368 ec26791_1024_1_17 ec26791_1024_1_164 (nat_lit 64) (ec26791_1024_1_353 ec26791_1024_1_30 ec26791_1024_1_17 ec26791_1024_1_289 ec26791_1024_1_361)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec26791_1024_1_95 ec26791_1024_1_278 (Nat.add ec26791_1024_1_240 ec26791_1024_1_374) ec26791_1024_1_67 ec26791_1024_1_41 (Nat.mul (nat_lit 2125) ec26791_1024_1_119) (Nat.mul (nat_lit 64) ec26791_1024_1_176) (ec26791_1024_1_307 ec26791_1024_1_38 ec26791_1024_1_119 (nat_lit 2125) (ec26791_1024_1_294 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_1024_1_403)) (ec26791_1024_1_304 ec26791_1024_1_17 ec26791_1024_1_176 (nat_lit 64) (ec26791_1024_1_292 ec26791_1024_1_11 ec26791_1024_1_17 ec26791_1024_1_127 ec26791_1024_1_395)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_1024_1_303 ec26791_1024_1_240 ec26791_1024_1_374 Bool.false Bool.false (ec26791_1024_1_311 ec26791_1024_1_223 Bool.false (nat_lit 639) (ec26791_1024_1_308 ec26791_1024_1_38 ec26791_1024_1_13 ec26791_1024_1_137 ec26791_1024_1_189 ec26791_1024_1_408 (ec26791_1024_1_294 ec26791_1024_1_31 ec26791_1024_1_13 ec26791_1024_1_208 ec26791_1024_1_385) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_1024_1_38 ec26791_1024_1_211 ec26791_1024_1_13 ec26791_1024_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_1024_1_13 ec26791_1024_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec26791_1024_1_303 ec26791_1024_1_250 ec26791_1024_1_288 Bool.false Bool.false (ec26791_1024_1_308 ec26791_1024_1_74 ec26791_1024_1_37 ec26791_1024_1_165 ec26791_1024_1_202 (ec26791_1024_1_304 ec26791_1024_1_38 ec26791_1024_1_137 (nat_lit 1485) ec26791_1024_1_408) (ec26791_1024_1_307 ec26791_1024_1_16 ec26791_1024_1_200 (nat_lit 64) (ec26791_1024_1_294 ec26791_1024_1_54 ec26791_1024_1_16 ec26791_1024_1_247 ec26791_1024_1_299)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec26791_1024_1_46 ec26791_1024_1_248 (Nat.add ec26791_1024_1_237 ec26791_1024_1_243) ec26791_1024_1_74 ec26791_1024_1_37 (Nat.mul (nat_lit 1485) ec26791_1024_1_93) (Nat.mul (nat_lit 64) ec26791_1024_1_117) (ec26791_1024_1_277 ec26791_1024_1_38 ec26791_1024_1_93 (nat_lit 1485) (ec26791_1024_1_269 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_1024_1_390)) (ec26791_1024_1_274 ec26791_1024_1_16 ec26791_1024_1_117 (nat_lit 64) (ec26791_1024_1_265 ec26791_1024_1_2 ec26791_1024_1_16 ec26791_1024_1_114 ec26791_1024_1_382)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_263 ec26791_1024_1_237 ec26791_1024_1_243 Bool.false Bool.false (ec26791_1024_1_273 ec26791_1024_1_228 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1024_1_263 ec26791_1024_1_62 ec26791_1024_1_34 ec26791_1024_1_125 ec26791_1024_1_188 (ec26791_1024_1_274 ec26791_1024_1_38 ec26791_1024_1_100 (nat_lit 297) (ec26791_1024_1_265 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_1024_1_390)) (ec26791_1024_1_277 ec26791_1024_1_14 ec26791_1024_1_175 (nat_lit 128) (ec26791_1024_1_269 ec26791_1024_1_19 ec26791_1024_1_14 ec26791_1024_1_210 ec26791_1024_1_264)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec26791_1024_1_49 ec26791_1024_1_282 (Nat.add ec26791_1024_1_216 ec26791_1024_1_235) ec26791_1024_1_62 ec26791_1024_1_34 (Nat.mul (nat_lit 297) ec26791_1024_1_101) (Nat.mul (nat_lit 128) ec26791_1024_1_173) (ec26791_1024_1_330 ec26791_1024_1_38 ec26791_1024_1_101 (nat_lit 297) (ec26791_1024_1_324 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_1024_1_399)) (ec26791_1024_1_334 ec26791_1024_1_14 ec26791_1024_1_173 (nat_lit 128) (ec26791_1024_1_319 ec26791_1024_1_25 ec26791_1024_1_14 ec26791_1024_1_256 ec26791_1024_1_316)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1024_1_327 ec26791_1024_1_216 ec26791_1024_1_235 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_327 ec26791_1024_1_214 Bool.false (nat_lit 593) (ec26791_1024_1_328 ec26791_1024_1_38 ec26791_1024_1_211 ec26791_1024_1_104 ec26791_1024_1_145 (ec26791_1024_1_319 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_1024_1_399) (ec26791_1024_1_324 ec26791_1024_1_12 ec26791_1024_1_211 ec26791_1024_1_121 ec26791_1024_1_388) ec26791_1024_1_345)) (ec26791_1024_1_328 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_1024_1_211) ec26791_1024_1_43 ec26791_1024_1_172 ec26791_1024_1_181 (ec26791_1024_1_334 ec26791_1024_1_211 ec26791_1024_1_140 (nat_lit 594) (ec26791_1024_1_319 ec26791_1024_1_12 ec26791_1024_1_211 ec26791_1024_1_121 ec26791_1024_1_388)) (ec26791_1024_1_330 ec26791_1024_1_14 ec26791_1024_1_158 (nat_lit 256) (ec26791_1024_1_324 ec26791_1024_1_25 ec26791_1024_1_14 ec26791_1024_1_256 ec26791_1024_1_316)) ec26791_1024_1_150.1))))) (ec26791_1024_1_273 ec26791_1024_1_222 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1024_1_263 ec26791_1024_1_32 ec26791_1024_1_16 ec26791_1024_1_187 ec26791_1024_1_126 (ec26791_1024_1_274 ec26791_1024_1_14 ec26791_1024_1_161 (nat_lit 10) (ec26791_1024_1_265 ec26791_1024_1_19 ec26791_1024_1_14 ec26791_1024_1_210 ec26791_1024_1_264)) (ec26791_1024_1_269 ec26791_1024_1_2 ec26791_1024_1_16 ec26791_1024_1_114 ec26791_1024_1_382) ec26791_1024_1_70))))) (ec26791_1024_1_311 ec26791_1024_1_284 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1024_1_293 ec26791_1024_1_144 ec26791_1024_1_17 ec26791_1024_1_252 ec26791_1024_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec26791_1024_1_293 ec26791_1024_1_40 ec26791_1024_1_16 ec26791_1024_1_195 ec26791_1024_1_197 (ec26791_1024_1_304 ec26791_1024_1_13 ec26791_1024_1_194 (nat_lit 10) (ec26791_1024_1_292 ec26791_1024_1_31 ec26791_1024_1_13 ec26791_1024_1_208 ec26791_1024_1_385)) (ec26791_1024_1_292 ec26791_1024_1_54 ec26791_1024_1_16 ec26791_1024_1_247 ec26791_1024_1_299)) (ec26791_1024_1_294 ec26791_1024_1_11 ec26791_1024_1_17 ec26791_1024_1_127 ec26791_1024_1_395) ec26791_1024_1_153)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1024_1_355 ec26791_1024_1_219 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1024_1_355 ec26791_1024_1_17 ec26791_1024_1_259 ec26791_1024_1_166 ec26791_1024_1_133 (ec26791_1024_1_360 ec26791_1024_1_30 ec26791_1024_1_17 ec26791_1024_1_289 ec26791_1024_1_361) (ec26791_1024_1_353 ec26791_1024_1_10 ec26791_1024_1_259 ec26791_1024_1_134 ec26791_1024_1_393) ec26791_1024_1_349))

theorem ec26791_1024_1_413 :
    @LE.le.{0} Real Real.instLE ec26791_1024_1_67 ec26791_1024_1_271 :=
  ec26791_1024_1_102 ec26791_1024_1_347 ec26791_1024_1_305 ec26791_1024_1_67 ec26791_1024_1_271 ec26791_1024_1_132 ec26791_1024_1_163 (ec26791_1024_1_368 ec26791_1024_1_38 ec26791_1024_1_88 (nat_lit 2125) (ec26791_1024_1_353 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_1024_1_405)) (ec26791_1024_1_369 ec26791_1024_1_259 ec26791_1024_1_129 (nat_lit 64) (ec26791_1024_1_360 ec26791_1024_1_10 ec26791_1024_1_259 ec26791_1024_1_134 ec26791_1024_1_393)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_1024_1_412

theorem ec26791_1024_1_414 :
    @LE.le.{0} Real Real.instLE ec26791_1024_1_262 ec26791_1024_1_57 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18044) ec26791_1024_1_52 ec26791_1024_1_346 ec26791_1024_1_312 ec26791_1024_1_262 ec26791_1024_1_57 ec26791_1024_1_159 ec26791_1024_1_143 (ec26791_1024_1_365 ec26791_1024_1_259 ec26791_1024_1_118 (nat_lit 128) (ec26791_1024_1_359 ec26791_1024_1_7 ec26791_1024_1_259 ec26791_1024_1_113 ec26791_1024_1_394)) (ec26791_1024_1_366 ec26791_1024_1_38 ec26791_1024_1_105 (nat_lit 4255) (ec26791_1024_1_362 (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_1024_1_406)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_1024_1_411

theorem ec26791_1024_1_415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_364 g) (Nat.add ec26791_1024_1_148 ec26791_1024_1_191) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_367 g ec26791_1024_1_67 ec26791_1024_1_271 ec26791_1024_1_148 ec26791_1024_1_191 (ec26791_1024_1_371 g ec26791_1024_1_38 ec26791_1024_1_91 (nat_lit 2125) (ec26791_1024_1_356 g (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_1024_1_401 g))) (ec26791_1024_1_370 g ec26791_1024_1_259 ec26791_1024_1_164 (nat_lit 64) (ec26791_1024_1_352 g ec26791_1024_1_30 ec26791_1024_1_259 (ec26791_1024_1_209 g) (ec26791_1024_1_357 g))) ec26791_1024_1_413

theorem ec26791_1024_1_416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_364 g) ec26791_1024_1_231 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_364 g) (Nat.add ec26791_1024_1_225 ec26791_1024_1_231) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1024_1_364 g) ec26791_1024_1_225 ec26791_1024_1_231 Bool.false Bool.false (ec26791_1024_1_415 g)

theorem ec26791_1024_1_417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_377 g) (Nat.add ec26791_1024_1_193 ec26791_1024_1_147) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1024_1_377 g) ec26791_1024_1_262 ec26791_1024_1_57 ec26791_1024_1_193 ec26791_1024_1_147 (ec26791_1024_1_381 g ec26791_1024_1_259 ec26791_1024_1_157 (nat_lit 128) (ec26791_1024_1_379 g ec26791_1024_1_27 ec26791_1024_1_259 (ec26791_1024_1_255 g) (ec26791_1024_1_375 g))) (ec26791_1024_1_380 g ec26791_1024_1_38 ec26791_1024_1_103 (nat_lit 4255) (ec26791_1024_1_376 g (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_1024_1_409 g))) ec26791_1024_1_414

theorem ec26791_1024_1_418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_377 g) ec26791_1024_1_232 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_377 g) (Nat.add ec26791_1024_1_226 ec26791_1024_1_232) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1024_1_377 g) ec26791_1024_1_226 ec26791_1024_1_232 Bool.false Bool.true (ec26791_1024_1_417 g)

theorem ec26791_1024_1_419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_364 g) (Nat.add ec26791_1024_1_225 ec26791_1024_1_231) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_416 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1024_1_364 g) ec26791_1024_1_219 Bool.false (nat_lit 63) (ec26791_1024_1_367 g ec26791_1024_1_259 (ec26791_1024_1_15 g) ec26791_1024_1_166 ec26791_1024_1_133 (ec26791_1024_1_356 g ec26791_1024_1_30 ec26791_1024_1_259 (ec26791_1024_1_209 g) (ec26791_1024_1_357 g)) (ec26791_1024_1_352 g ec26791_1024_1_10 (ec26791_1024_1_15 g) ec26791_1024_1_134 (ec26791_1024_1_392 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_1024_1_254 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec26791_1024_1_410)))

theorem ec26791_1024_1_420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_1024_1_67 (ec26791_1024_1_39 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_102 (ec26791_1024_1_348 g) ec26791_1024_1_305 ec26791_1024_1_67 (ec26791_1024_1_39 g) ec26791_1024_1_132 ec26791_1024_1_163 (ec26791_1024_1_370 g ec26791_1024_1_38 ec26791_1024_1_88 (nat_lit 2125) (ec26791_1024_1_352 g (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_1024_1_401 g))) (ec26791_1024_1_371 g (ec26791_1024_1_15 g) ec26791_1024_1_129 (nat_lit 64) (ec26791_1024_1_356 g ec26791_1024_1_10 (ec26791_1024_1_15 g) ec26791_1024_1_134 (ec26791_1024_1_392 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_1024_1_419 g)

theorem ec26791_1024_1_421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) (Nat.add ec26791_1024_1_122 ec26791_1024_1_185) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1024_1_325 g) ec26791_1024_1_67 (ec26791_1024_1_39 g) ec26791_1024_1_122 ec26791_1024_1_185 (ec26791_1024_1_337 g ec26791_1024_1_38 ec26791_1024_1_97 (nat_lit 2125) (ec26791_1024_1_326 g (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4515840)) (ec26791_1024_1_398 g))) (ec26791_1024_1_335 g (ec26791_1024_1_15 g) ec26791_1024_1_155 (nat_lit 64) (ec26791_1024_1_314 g ec26791_1024_1_24 (ec26791_1024_1_15 g) (ec26791_1024_1_258 g) (ec26791_1024_1_323 g))) (ec26791_1024_1_420 g)

theorem ec26791_1024_1_422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) (Nat.mul (Nat.succ (nat_lit 511)) ec26791_1024_1_221) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_333 g ec26791_1024_1_221 Bool.false (nat_lit 511) (ec26791_1024_1_421 g)

theorem ec26791_1024_1_423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) ec26791_1024_1_233 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1024_1_325 g) (Nat.add ec26791_1024_1_242 ec26791_1024_1_233) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_331 g ec26791_1024_1_242 ec26791_1024_1_233 Bool.false Bool.true (ec26791_1024_1_422 g)

theorem ec26791_1024_1_424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE ec26791_1024_1_254 (ec26791_1024_1_204 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE ec26791_1024_1_254 (ec26791_1024_1_204 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4515840) ec26791_1024_1_50 (ec26791_1024_1_283 g) (Nat.add ec26791_1024_1_339 ec26791_1024_1_280) (ec26791_1024_1_331 g ec26791_1024_1_339 ec26791_1024_1_280 Bool.true Bool.true (ec26791_1024_1_423 g (ec26791_1024_1_333 g ec26791_1024_1_218 Bool.true (nat_lit 63) (ec26791_1024_1_336 g (ec26791_1024_1_215 g) ec26791_1024_1_57 ec26791_1024_1_177 ec26791_1024_1_116 (ec26791_1024_1_337 g (ec26791_1024_1_213 g) ec26791_1024_1_128 (nat_lit 128) (ec26791_1024_1_326 g ec26791_1024_1_6 (ec26791_1024_1_213 g) ec26791_1024_1_139 (ec26791_1024_1_386 g))) (ec26791_1024_1_335 g ec26791_1024_1_38 ec26791_1024_1_87 (nat_lit 4255) (ec26791_1024_1_404 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18044) ec26791_1024_1_52 (ec26791_1024_1_372 g) ec26791_1024_1_312 (ec26791_1024_1_215 g) ec26791_1024_1_57 ec26791_1024_1_159 ec26791_1024_1_143 (ec26791_1024_1_380 g (ec26791_1024_1_213 g) ec26791_1024_1_118 (nat_lit 128) (ec26791_1024_1_376 g ec26791_1024_1_7 (ec26791_1024_1_213 g) ec26791_1024_1_113 (ec26791_1024_1_400 g))) (ec26791_1024_1_381 g ec26791_1024_1_38 ec26791_1024_1_105 (nat_lit 4255) (ec26791_1024_1_379 g (nat_lit 1) ec26791_1024_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_1024_1_409 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec26791_1024_1_418 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1024_1_377 g) ec26791_1024_1_220 Bool.true (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_1024_1_377 g) (ec26791_1024_1_213 g) ec26791_1024_1_259 ec26791_1024_1_130 ec26791_1024_1_178 (ec26791_1024_1_379 g ec26791_1024_1_7 (ec26791_1024_1_213 g) ec26791_1024_1_113 (ec26791_1024_1_400 g)) (ec26791_1024_1_376 g ec26791_1024_1_27 ec26791_1024_1_259 (ec26791_1024_1_255 g) (ec26791_1024_1_375 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec26791_1024_1_204 g) ec26791_1024_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec26791_1024_1_254 (ec26791_1024_1_204 g) h) ((ec26791_1024_1_154 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1024_1_254 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1024_1_410 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g))))))))))) (ec26791_1024_1_331 g ec26791_1024_1_180 ec26791_1024_1_238 Bool.true Bool.false (ec26791_1024_1_333 g ec26791_1024_1_112 Bool.true (nat_lit 815679) (ec26791_1024_1_336 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1024_1_38 (nat_lit 0) ec26791_1024_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_1024_1_325 g)) (ec26791_1024_1_404 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec26791_1024_1_333 g ec26791_1024_1_227 Bool.false (nat_lit 8191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_1024_1_325 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec26791_1024_1_15 g)) (ec26791_1024_1_213 g) ec26791_1024_1_192 ec26791_1024_1_146 (ec26791_1024_1_337 g (ec26791_1024_1_15 g) ec26791_1024_1_167 (nat_lit 4) (ec26791_1024_1_326 g ec26791_1024_1_24 (ec26791_1024_1_15 g) (ec26791_1024_1_258 g) (ec26791_1024_1_323 g))) (ec26791_1024_1_314 g ec26791_1024_1_6 (ec26791_1024_1_213 g) ec26791_1024_1_139 (ec26791_1024_1_386 g)) (ec26791_1024_1_154 g).2.1)))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def scale : OAI.NumberTheory.ABC.Scale where
  S := g.C ^ 4
  hS := by exact (@Classical.byContradiction (@LE.le Real Real.instLE ec26791_1024_1_254 (ec26791_1024_1_204 g)) (ec26791_1024_1_424 g))
  n := g.Q ^ 2
  hn := Nat.one_le_pow _ _ g.Q_pos

def size : ℝ := g.scale.n * g.scale.B

def height : ℝ := 4 * g.C * g.H

@[reducible] noncomputable def ec26791_1900_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_1900_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_1900_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1900_1_4

@[reducible] noncomputable def ec26791_1900_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_1900_1_3

@[reducible] noncomputable def ec26791_1900_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_1900_1_11

@[reducible] noncomputable def ec26791_1900_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1900_1_0

@[reducible] noncomputable def ec26791_1900_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1900_1_13

@[reducible] noncomputable def ec26791_1900_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_1900_1_9

@[reducible] noncomputable def ec26791_1900_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1900_1_12

@[reducible] noncomputable def ec26791_1900_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1900_1_6

@[reducible] noncomputable def ec26791_1900_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_1900_1_5

@[reducible] noncomputable def ec26791_1900_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_11

@[reducible] noncomputable def ec26791_1900_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1900_1_7

@[reducible] noncomputable def ec26791_1900_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1900_1_2

@[reducible] noncomputable def ec26791_1900_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec26791_1900_1_19 g)

@[reducible] noncomputable def ec26791_1900_1_42 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec26791_1900_1_16 g)

@[reducible] noncomputable def ec26791_1900_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1900_1_32

@[reducible] noncomputable def ec26791_1900_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1900_1_33

@[reducible] noncomputable def ec26791_1900_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1900_1_28

@[reducible] noncomputable def ec26791_1900_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1900_1_24

@[reducible] noncomputable def ec26791_1900_1_53 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1900_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1900_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_1900_1_21

@[reducible] noncomputable def ec26791_1900_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1900_1_21

@[reducible] noncomputable def ec26791_1900_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_1900_1_26

@[reducible] noncomputable def ec26791_1900_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1900_1_27

@[reducible] noncomputable def ec26791_1900_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_31

@[reducible] noncomputable def ec26791_1900_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_1900_1_29

@[reducible] noncomputable def ec26791_1900_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_1900_1_31

@[reducible] noncomputable def ec26791_1900_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1900_1_25

@[reducible] noncomputable def ec26791_1900_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57

@[reducible] noncomputable def ec26791_1900_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1900_1_56

@[reducible] noncomputable def ec26791_1900_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1900_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1900_1_54

@[reducible] noncomputable def ec26791_1900_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1900_1_48

@[reducible] noncomputable def ec26791_1900_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164))

@[reducible] noncomputable def ec26791_1900_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044))

@[reducible] noncomputable def ec26791_1900_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856))

@[reducible] noncomputable def ec26791_1900_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_1900_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384))

@[reducible] noncomputable def ec26791_1900_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec26791_1900_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064))

@[reducible] noncomputable def ec26791_1900_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec26791_1900_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec26791_1900_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784))

@[reducible] noncomputable def ec26791_1900_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec26791_1900_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_166 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1900_1_20

@[reducible] noncomputable def ec26791_1900_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1900_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_1900_1_12 ec26791_1900_1_17 ec26791_1900_1_135

@[reducible] noncomputable def ec26791_1900_1_223 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_23 (ec26791_1900_1_16 g) ec26791_1900_1_144

@[reducible] noncomputable def ec26791_1900_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1900_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_1900_1_7 ec26791_1900_1_17 ec26791_1900_1_123

@[reducible] noncomputable def ec26791_1900_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1900_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_1900_1_2 ec26791_1900_1_14 ec26791_1900_1_146

@[reducible] noncomputable def ec26791_1900_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1900_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_1900_1_0 ec26791_1900_1_14 ec26791_1900_1_141

@[reducible] noncomputable def ec26791_1900_1_227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_1900_1_219 g)

@[reducible] noncomputable def ec26791_1900_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec26791_1900_1_227 g)

@[reducible] noncomputable def ec26791_1900_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1900_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_1900_1_27 ec26791_1900_1_15 ec26791_1900_1_222

@[reducible] noncomputable def ec26791_1900_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1900_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_1900_1_32 ec26791_1900_1_15 ec26791_1900_1_224

@[reducible] noncomputable def ec26791_1900_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1900_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_1900_1_33 ec26791_1900_1_18 ec26791_1900_1_225

@[reducible] noncomputable def ec26791_1900_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1900_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_1900_1_24 ec26791_1900_1_18 ec26791_1900_1_226

@[reducible] noncomputable def ec26791_1900_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1900_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_1900_1_13 ec26791_1900_1_229 ec26791_1900_1_156

@[reducible] noncomputable def ec26791_1900_1_279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_1900_1_5) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) ec26791_1900_1_5 (ec26791_1900_1_227 g) ec26791_1900_1_133

@[reducible] noncomputable def ec26791_1900_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1900_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_1900_1_6 ec26791_1900_1_229 ec26791_1900_1_153

@[reducible] noncomputable def ec26791_1900_1_281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_1900_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec26791_1900_1_9 (ec26791_1900_1_227 g) ec26791_1900_1_129

@[reducible] noncomputable def ec26791_1900_1_287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271

@[reducible] noncomputable def ec26791_1900_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270

@[reducible] noncomputable def ec26791_1900_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1900_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_1900_1_48 ec26791_1900_1_14 ec26791_1900_1_269

@[reducible] noncomputable def ec26791_1900_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1900_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_1900_1_56 ec26791_1900_1_14 ec26791_1900_1_268

@[reducible] noncomputable def ec26791_1900_1_304 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_1900_1_26) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec26791_1900_1_26 (ec26791_1900_1_16 g) (ec26791_1900_1_281 g)

@[reducible] noncomputable def ec26791_1900_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_1900_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_1900_1_28 ec26791_1900_1_18 ec26791_1900_1_280

@[reducible] noncomputable def ec26791_1900_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_1900_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) ec26791_1900_1_29 (ec26791_1900_1_19 g) (ec26791_1900_1_279 g)

@[reducible] noncomputable def ec26791_1900_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1900_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_1900_1_25 ec26791_1900_1_18 ec26791_1900_1_278

@[reducible] noncomputable def ec26791_1900_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_1900_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_1900_1_3 ec26791_1900_1_277 ec26791_1900_1_131

@[reducible] noncomputable def ec26791_1900_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1900_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_1900_1_4 ec26791_1900_1_282 ec26791_1900_1_126

@[reducible] noncomputable def ec26791_1900_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_11) :=
  ec26791_1900_1_23 ec26791_1900_1_282 ec26791_1900_1_144

@[reducible] noncomputable def ec26791_1900_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302

@[reducible] noncomputable def ec26791_1900_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303

@[reducible] noncomputable def ec26791_1900_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307

@[reducible] noncomputable def ec26791_1900_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g)

@[reducible] noncomputable def ec26791_1900_1_350 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305

@[reducible] noncomputable def ec26791_1900_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)

@[reducible] noncomputable def ec26791_1900_1_375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312

@[reducible] noncomputable def ec26791_1900_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1900_1_21) :=
  ec26791_1900_1_53 ec26791_1900_1_17 ec26791_1900_1_313

@[reducible] noncomputable def ec26791_1900_1_379 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_31) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_59 ec26791_1900_1_282 (ec26791_1900_1_223 g)

@[reducible] noncomputable def ec26791_1900_1_380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1900_1_21) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_53 (ec26791_1900_1_19 g) ec26791_1900_1_313

@[reducible] noncomputable def ec26791_1900_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1900_1_31) :=
  ec26791_1900_1_59 ec26791_1900_1_17 ec26791_1900_1_314

@[reducible] noncomputable def ec26791_1900_1_388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_1900_1_105 ec26791_1900_1_378

@[reducible] noncomputable def ec26791_1900_1_389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_89 (ec26791_1900_1_379 g)

@[reducible] noncomputable def ec26791_1900_1_395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_105 (ec26791_1900_1_380 g)

@[reducible] noncomputable def ec26791_1900_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_1900_1_89 ec26791_1900_1_381

@[reducible] noncomputable def ec26791_1964_1_2 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_1964_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) (nat_lit 1)

@[reducible] noncomputable def ec26791_1964_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_1964_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec26791_1964_1_2 g)

@[reducible] noncomputable def ec26791_1964_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_1964_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_1964_1_2 g)

@[reducible] noncomputable def ec26791_1964_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_3

@[reducible] noncomputable def ec26791_1964_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_1964_1_4

@[reducible] noncomputable def ec26791_1964_1_15 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_1964_1_6 g)

@[reducible] noncomputable def ec26791_1964_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_12

@[reducible] noncomputable def ec26791_1964_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_19

@[reducible] noncomputable def ec26791_1964_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_24

@[reducible] noncomputable def ec26791_1964_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_1964_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_1964_1_29 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) (nat_lit 1) ec26791_1964_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42949671972891651996))

@[reducible] noncomputable def ec26791_1964_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_27

@[reducible] noncomputable def ec26791_1964_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_32

@[reducible] noncomputable def ec26791_1964_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_33

@[reducible] noncomputable def ec26791_1964_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_10

@[reducible] noncomputable def ec26791_1964_1_42 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_1964_1_38 g)

@[reducible] noncomputable def ec26791_1964_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_1964_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_1964_1_4 ec26791_1964_1_64 ec26791_1964_1_28

@[reducible] noncomputable def ec26791_1964_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) ec26791_1964_1_3 ec26791_1964_1_64 ec26791_1964_1_29

@[reducible] noncomputable def ec26791_1964_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71

@[reducible] noncomputable def ec26791_1964_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) ec26791_1964_1_12 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_72

@[reducible] noncomputable def ec26791_1964_1_87 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_19) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) ec26791_1964_1_19 (ec26791_1964_1_15 g) (ec26791_1964_1_83 g)

@[reducible] noncomputable def ec26791_1964_1_92 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_24) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) ec26791_1964_1_24 (ec26791_1964_1_2 g) (ec26791_1964_1_87 g)

@[reducible] noncomputable def ec26791_1964_1_96 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_27) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) ec26791_1964_1_27 (ec26791_1964_1_42 g) (ec26791_1964_1_92 g)

@[reducible] noncomputable def ec26791_1964_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_32) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) ec26791_1964_1_32 (ec26791_1964_1_7 g) (ec26791_1964_1_96 g)

@[reducible] noncomputable def ec26791_1964_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) ec26791_1964_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) ec26791_1964_1_33 (ec26791_1964_1_11 g) (ec26791_1964_1_97 g)

@[reducible] noncomputable def ec26791_1964_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)

@[reducible] noncomputable def ec26791_2035_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_2035_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_2035_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2035_1_2

@[reducible] noncomputable def ec26791_2035_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2035_1_3

@[reducible] noncomputable def ec26791_2035_1_22 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_2035_1_11

@[reducible] noncomputable def ec26791_2035_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2035_1_4

@[reducible] noncomputable def ec26791_2035_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2035_1_13

@[reducible] noncomputable def ec26791_2035_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2035_1_0

@[reducible] noncomputable def ec26791_2035_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2035_1_12

@[reducible] noncomputable def ec26791_2035_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2035_1_9

@[reducible] noncomputable def ec26791_2035_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2035_1_5

@[reducible] noncomputable def ec26791_2035_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_11

@[reducible] noncomputable def ec26791_2035_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2035_1_7

@[reducible] noncomputable def ec26791_2035_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2035_1_6

@[reducible] noncomputable def ec26791_2035_1_35 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec26791_2035_1_18 g)

@[reducible] noncomputable def ec26791_2035_1_41 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec26791_2035_1_16 g)

@[reducible] noncomputable def ec26791_2035_1_47 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2035_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2035_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_2035_1_23

@[reducible] noncomputable def ec26791_2035_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2035_1_23

@[reducible] noncomputable def ec26791_2035_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2035_1_20

@[reducible] noncomputable def ec26791_2035_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2035_1_24

@[reducible] noncomputable def ec26791_2035_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2035_1_28

@[reducible] noncomputable def ec26791_2035_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2035_1_27

@[reducible] noncomputable def ec26791_2035_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2035_1_33

@[reducible] noncomputable def ec26791_2035_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2035_1_29

@[reducible] noncomputable def ec26791_2035_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2035_1_25

@[reducible] noncomputable def ec26791_2035_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_31

@[reducible] noncomputable def ec26791_2035_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_2035_1_31

@[reducible] noncomputable def ec26791_2035_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2035_1_32

@[reducible] noncomputable def ec26791_2035_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2035_1_60

@[reducible] noncomputable def ec26791_2035_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2035_1_52

@[reducible] noncomputable def ec26791_2035_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2035_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2035_1_48

@[reducible] noncomputable def ec26791_2035_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec26791_2035_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec26791_2035_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784))

@[reducible] noncomputable def ec26791_2035_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_2035_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384))

@[reducible] noncomputable def ec26791_2035_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164))

@[reducible] noncomputable def ec26791_2035_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856))

@[reducible] noncomputable def ec26791_2035_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064))

@[reducible] noncomputable def ec26791_2035_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044))

@[reducible] noncomputable def ec26791_2035_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec26791_2035_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec26791_2035_1_220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_163 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2035_1_30

@[reducible] noncomputable def ec26791_2035_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2035_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_2035_1_9 ec26791_2035_1_14 ec26791_2035_1_142

@[reducible] noncomputable def ec26791_2035_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2035_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_2035_1_12 ec26791_2035_1_19 ec26791_2035_1_148

@[reducible] noncomputable def ec26791_2035_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2035_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_2035_1_7 ec26791_2035_1_19 ec26791_2035_1_138

@[reducible] noncomputable def ec26791_2035_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_22 (ec26791_2035_1_18 g) ec26791_2035_1_122

@[reducible] noncomputable def ec26791_2035_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2035_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_2035_1_2 ec26791_2035_1_14 ec26791_2035_1_149

@[reducible] noncomputable def ec26791_2035_1_229 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_2035_1_220 g)

@[reducible] noncomputable def ec26791_2035_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec26791_2035_1_229 g)

@[reducible] noncomputable def ec26791_2035_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2035_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_2035_1_20 ec26791_2035_1_17 ec26791_2035_1_226

@[reducible] noncomputable def ec26791_2035_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2035_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_2035_1_28 ec26791_2035_1_17 ec26791_2035_1_222

@[reducible] noncomputable def ec26791_2035_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2035_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_2035_1_32 ec26791_2035_1_15 ec26791_2035_1_224

@[reducible] noncomputable def ec26791_2035_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2035_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_2035_1_27 ec26791_2035_1_15 ec26791_2035_1_223

@[reducible] noncomputable def ec26791_2035_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2035_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_2035_1_13 ec26791_2035_1_228 ec26791_2035_1_129

@[reducible] noncomputable def ec26791_2035_1_279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2035_1_0) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec26791_2035_1_0 (ec26791_2035_1_229 g) ec26791_2035_1_139

@[reducible] noncomputable def ec26791_2035_1_280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2035_1_5) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) ec26791_2035_1_5 (ec26791_2035_1_229 g) ec26791_2035_1_135

@[reducible] noncomputable def ec26791_2035_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2035_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_2035_1_6 ec26791_2035_1_228 ec26791_2035_1_131

@[reducible] noncomputable def ec26791_2035_1_283 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268

@[reducible] noncomputable def ec26791_2035_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269

@[reducible] noncomputable def ec26791_2035_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2035_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_2035_1_52 ec26791_2035_1_14 ec26791_2035_1_271

@[reducible] noncomputable def ec26791_2035_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2035_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_2035_1_60 ec26791_2035_1_14 ec26791_2035_1_270

@[reducible] noncomputable def ec26791_2035_1_304 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2035_1_25) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec26791_2035_1_25 (ec26791_2035_1_18 g) (ec26791_2035_1_279 g)

@[reducible] noncomputable def ec26791_2035_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2035_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_2035_1_24 ec26791_2035_1_17 ec26791_2035_1_278

@[reducible] noncomputable def ec26791_2035_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2035_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) ec26791_2035_1_29 (ec26791_2035_1_16 g) (ec26791_2035_1_280 g)

@[reducible] noncomputable def ec26791_2035_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2035_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_2035_1_33 ec26791_2035_1_17 ec26791_2035_1_281

@[reducible] noncomputable def ec26791_2035_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2035_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_2035_1_3 ec26791_2035_1_277 ec26791_2035_1_133

@[reducible] noncomputable def ec26791_2035_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2035_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_2035_1_4 ec26791_2035_1_282 ec26791_2035_1_147

@[reducible] noncomputable def ec26791_2035_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_11) :=
  ec26791_2035_1_22 ec26791_2035_1_282 ec26791_2035_1_122

@[reducible] noncomputable def ec26791_2035_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302

@[reducible] noncomputable def ec26791_2035_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303

@[reducible] noncomputable def ec26791_2035_1_337 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g)

@[reducible] noncomputable def ec26791_2035_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307

@[reducible] noncomputable def ec26791_2035_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)

@[reducible] noncomputable def ec26791_2035_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305

@[reducible] noncomputable def ec26791_2035_1_375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312

@[reducible] noncomputable def ec26791_2035_1_378 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2035_1_23) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_47 (ec26791_2035_1_16 g) ec26791_2035_1_313

@[reducible] noncomputable def ec26791_2035_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_31) :=
  ec26791_2035_1_59 ec26791_2035_1_19 ec26791_2035_1_314

@[reducible] noncomputable def ec26791_2035_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2035_1_23) :=
  ec26791_2035_1_47 ec26791_2035_1_19 ec26791_2035_1_313

@[reducible] noncomputable def ec26791_2035_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2035_1_31) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_59 ec26791_2035_1_282 (ec26791_2035_1_225 g)

@[reducible] noncomputable def ec26791_2035_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_2035_1_105 ec26791_2035_1_380

@[reducible] noncomputable def ec26791_2035_1_388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_105 (ec26791_2035_1_378 g)

@[reducible] noncomputable def ec26791_2035_1_394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_93 (ec26791_2035_1_381 g)

@[reducible] noncomputable def ec26791_2035_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_2035_1_93 ec26791_2035_1_379

@[reducible] noncomputable def ec26791_2104_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) (nat_lit 1)

@[reducible] noncomputable def ec26791_2104_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_2104_1_5 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_2104_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_1

@[reducible] noncomputable def ec26791_2104_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2104_1_2

@[reducible] noncomputable def ec26791_2104_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_9

@[reducible] noncomputable def ec26791_2104_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_16

@[reducible] noncomputable def ec26791_2104_1_24 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) (nat_lit 1) ec26791_2104_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 654360006946716))

@[reducible] noncomputable def ec26791_2104_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_2104_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_23

@[reducible] noncomputable def ec26791_2104_1_27 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_2104_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_2104_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_26

@[reducible] noncomputable def ec26791_2104_1_31 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_3 (ec26791_2104_1_25 g)

@[reducible] noncomputable def ec26791_2104_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_30

@[reducible] noncomputable def ec26791_2104_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_32

@[reducible] noncomputable def ec26791_2104_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_29 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_8

@[reducible] noncomputable def ec26791_2104_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_2104_1_40 g)

@[reducible] noncomputable def ec26791_2104_1_60 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_29 ec26791_2104_1_17 (ec26791_2104_1_25 g)

@[reducible] noncomputable def ec26791_2104_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_3 (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ec26791_2104_1_6 (ec26791_2104_1_25 g))

@[reducible] noncomputable def ec26791_2104_1_66 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_2104_1_63 g)

@[reducible] noncomputable def ec26791_2104_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_2104_1_60 g)

@[reducible] noncomputable def ec26791_2104_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) ec26791_2104_1_1 ec26791_2104_1_68 ec26791_2104_1_24

@[reducible] noncomputable def ec26791_2104_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2104_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_2104_1_2 ec26791_2104_1_68 ec26791_2104_1_27

@[reducible] noncomputable def ec26791_2104_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75

@[reducible] noncomputable def ec26791_2104_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) ec26791_2104_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_74

@[reducible] noncomputable def ec26791_2104_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) ec26791_2104_1_16 (ec26791_2104_1_46 g) (ec26791_2104_1_85 g)

@[reducible] noncomputable def ec26791_2104_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_23) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) ec26791_2104_1_23 (ec26791_2104_1_5 g) (ec26791_2104_1_94 g)

@[reducible] noncomputable def ec26791_2104_1_100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_26) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) ec26791_2104_1_26 (ec26791_2104_1_67 g) (ec26791_2104_1_97 g)

@[reducible] noncomputable def ec26791_2104_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_30) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) ec26791_2104_1_30 (ec26791_2104_1_31 g) (ec26791_2104_1_100 g)

@[reducible] noncomputable def ec26791_2104_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) ec26791_2104_1_32) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) ec26791_2104_1_32 (ec26791_2104_1_66 g) (ec26791_2104_1_102 g)

@[reducible] noncomputable def ec26791_2104_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)

@[reducible] noncomputable def ec26791_2342_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) (nat_lit 1)

@[reducible] noncomputable def ec26791_2342_1_1 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_2342_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec26791_2342_1_1 g)

@[reducible] noncomputable def ec26791_2342_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_0

@[reducible] noncomputable def ec26791_2342_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2342_1_1 g)

@[reducible] noncomputable def ec26791_2342_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2342_1_4 g)

@[reducible] noncomputable def ec26791_2342_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_6

@[reducible] noncomputable def ec26791_2342_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_11

@[reducible] noncomputable def ec26791_2342_1_14 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) (nat_lit 1) ec26791_2342_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17179866567714012659716))

@[reducible] noncomputable def ec26791_2342_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_13

@[reducible] noncomputable def ec26791_2342_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_15

@[reducible] noncomputable def ec26791_2342_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_17

@[reducible] noncomputable def ec26791_2342_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_18

@[reducible] noncomputable def ec26791_2342_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_16 (ec26791_2342_1_4 g) ec26791_2342_1_5

@[reducible] noncomputable def ec26791_2342_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2342_1_26 g)

@[reducible] noncomputable def ec26791_2342_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) ec26791_2342_1_0 ec26791_2342_1_48 ec26791_2342_1_14

@[reducible] noncomputable def ec26791_2342_1_60 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) ec26791_2342_1_6 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2342_1_55

@[reducible] noncomputable def ec26791_2342_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) ec26791_2342_1_11 (ec26791_2342_1_26 g) (ec26791_2342_1_60 g)

@[reducible] noncomputable def ec26791_2342_1_70 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) ec26791_2342_1_13 (ec26791_2342_1_1 g) (ec26791_2342_1_68 g)

@[reducible] noncomputable def ec26791_2342_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_15) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) ec26791_2342_1_15 (ec26791_2342_1_32 g) (ec26791_2342_1_70 g)

@[reducible] noncomputable def ec26791_2342_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_17) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) ec26791_2342_1_17 (ec26791_2342_1_9 g) (ec26791_2342_1_72 g)

@[reducible] noncomputable def ec26791_2342_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) ec26791_2342_1_18) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) ec26791_2342_1_18 (ec26791_2342_1_8 g) (ec26791_2342_1_73 g)

@[reducible] noncomputable def ec26791_2342_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)

@[reducible] noncomputable def ec26791_2686_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec26791_2686_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_2686_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_4

@[reducible] noncomputable def ec26791_2686_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2686_1_2

@[reducible] noncomputable def ec26791_2686_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2686_1_3

@[reducible] noncomputable def ec26791_2686_1_24 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_2686_1_11

@[reducible] noncomputable def ec26791_2686_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2686_1_13

@[reducible] noncomputable def ec26791_2686_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2686_1_1

@[reducible] noncomputable def ec26791_2686_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2686_1_6

@[reducible] noncomputable def ec26791_2686_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_11

@[reducible] noncomputable def ec26791_2686_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2686_1_9

@[reducible] noncomputable def ec26791_2686_1_31 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2686_1_4 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_2686_1_4

@[reducible] noncomputable def ec26791_2686_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2686_1_7

@[reducible] noncomputable def ec26791_2686_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2686_1_5

@[reducible] noncomputable def ec26791_2686_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2686_1_12

@[reducible] noncomputable def ec26791_2686_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec26791_2686_1_18 g)

@[reducible] noncomputable def ec26791_2686_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec26791_2686_1_16 g)

@[reducible] noncomputable def ec26791_2686_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2686_1_32

@[reducible] noncomputable def ec26791_2686_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2686_1_21

@[reducible] noncomputable def ec26791_2686_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_20

@[reducible] noncomputable def ec26791_2686_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2686_1_28

@[reducible] noncomputable def ec26791_2686_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2686_1_26

@[reducible] noncomputable def ec26791_2686_1_53 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2686_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec26791_2686_1_20

@[reducible] noncomputable def ec26791_2686_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2686_1_30

@[reducible] noncomputable def ec26791_2686_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec26791_2686_1_29

@[reducible] noncomputable def ec26791_2686_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2686_1_34

@[reducible] noncomputable def ec26791_2686_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_29

@[reducible] noncomputable def ec26791_2686_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2686_1_27

@[reducible] noncomputable def ec26791_2686_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2686_1_33

@[reducible] noncomputable def ec26791_2686_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2686_1_48

@[reducible] noncomputable def ec26791_2686_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58

@[reducible] noncomputable def ec26791_2686_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2686_1_57

@[reducible] noncomputable def ec26791_2686_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2686_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2686_1_50

@[reducible] noncomputable def ec26791_2686_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784))

@[reducible] noncomputable def ec26791_2686_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec26791_2686_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164))

@[reducible] noncomputable def ec26791_2686_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec26791_2686_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_2686_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856))

@[reducible] noncomputable def ec26791_2686_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384))

@[reducible] noncomputable def ec26791_2686_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064))

@[reducible] noncomputable def ec26791_2686_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec26791_2686_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044))

@[reducible] noncomputable def ec26791_2686_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec26791_2686_1_218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_166 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2686_1_25

@[reducible] noncomputable def ec26791_2686_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2686_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_2686_1_2 ec26791_2686_1_14 ec26791_2686_1_130

@[reducible] noncomputable def ec26791_2686_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2686_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_2686_1_12 ec26791_2686_1_15 ec26791_2686_1_132

@[reducible] noncomputable def ec26791_2686_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_4) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_31 (ec26791_2686_1_16 g) ec26791_2686_1_149

@[reducible] noncomputable def ec26791_2686_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2686_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_2686_1_7 ec26791_2686_1_15 ec26791_2686_1_131

@[reducible] noncomputable def ec26791_2686_1_227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_24 (ec26791_2686_1_18 g) ec26791_2686_1_148

@[reducible] noncomputable def ec26791_2686_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2686_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_2686_1_9 ec26791_2686_1_14 ec26791_2686_1_143

@[reducible] noncomputable def ec26791_2686_1_232 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_2686_1_218 g)

@[reducible] noncomputable def ec26791_2686_1_233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec26791_2686_1_232 g)

@[reducible] noncomputable def ec26791_2686_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_2686_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_2686_1_21 ec26791_2686_1_19 ec26791_2686_1_223

@[reducible] noncomputable def ec26791_2686_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2686_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_2686_1_32 ec26791_2686_1_17 ec26791_2686_1_226

@[reducible] noncomputable def ec26791_2686_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2686_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_2686_1_34 ec26791_2686_1_17 ec26791_2686_1_224

@[reducible] noncomputable def ec26791_2686_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_2686_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_2686_1_30 ec26791_2686_1_19 ec26791_2686_1_228

@[reducible] noncomputable def ec26791_2686_1_277 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2686_1_1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec26791_2686_1_1 (ec26791_2686_1_232 g) ec26791_2686_1_136

@[reducible] noncomputable def ec26791_2686_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2686_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_2686_1_6 ec26791_2686_1_229 ec26791_2686_1_123

@[reducible] noncomputable def ec26791_2686_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2686_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_2686_1_13 ec26791_2686_1_229 ec26791_2686_1_160

@[reducible] noncomputable def ec26791_2686_1_280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2686_1_5) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) ec26791_2686_1_5 (ec26791_2686_1_232 g) ec26791_2686_1_137

@[reducible] noncomputable def ec26791_2686_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267

@[reducible] noncomputable def ec26791_2686_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270

@[reducible] noncomputable def ec26791_2686_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_2686_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_2686_1_48 ec26791_2686_1_14 ec26791_2686_1_268

@[reducible] noncomputable def ec26791_2686_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_2686_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_2686_1_57 ec26791_2686_1_14 ec26791_2686_1_269

@[reducible] noncomputable def ec26791_2686_1_303 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) ec26791_2686_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) ec26791_2686_1_33 (ec26791_2686_1_16 g) (ec26791_2686_1_280 g)

@[reducible] noncomputable def ec26791_2686_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_2686_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_2686_1_26 ec26791_2686_1_19 ec26791_2686_1_279

@[reducible] noncomputable def ec26791_2686_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec26791_2686_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec26791_2686_1_28 ec26791_2686_1_19 ec26791_2686_1_278

@[reducible] noncomputable def ec26791_2686_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec26791_2686_1_27) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec26791_2686_1_27 (ec26791_2686_1_18 g) (ec26791_2686_1_277 g)

@[reducible] noncomputable def ec26791_2686_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2686_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_2686_1_3 ec26791_2686_1_276 ec26791_2686_1_134

@[reducible] noncomputable def ec26791_2686_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_11) :=
  ec26791_2686_1_24 ec26791_2686_1_281 ec26791_2686_1_148

@[reducible] noncomputable def ec26791_2686_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_4) :=
  ec26791_2686_1_31 ec26791_2686_1_281 ec26791_2686_1_149

@[reducible] noncomputable def ec26791_2686_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302

@[reducible] noncomputable def ec26791_2686_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301

@[reducible] noncomputable def ec26791_2686_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g)

@[reducible] noncomputable def ec26791_2686_1_346 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)

@[reducible] noncomputable def ec26791_2686_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305

@[reducible] noncomputable def ec26791_2686_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304

@[reducible] noncomputable def ec26791_2686_1_375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309

@[reducible] noncomputable def ec26791_2686_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_29) :=
  ec26791_2686_1_56 ec26791_2686_1_15 ec26791_2686_1_312

@[reducible] noncomputable def ec26791_2686_1_379 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_2686_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_56 ec26791_2686_1_281 (ec26791_2686_1_227 g)

@[reducible] noncomputable def ec26791_2686_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_20) :=
  ec26791_2686_1_53 ec26791_2686_1_15 ec26791_2686_1_313

@[reducible] noncomputable def ec26791_2686_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_2686_1_20) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_53 ec26791_2686_1_281 (ec26791_2686_1_225 g)

@[reducible] noncomputable def ec26791_2686_1_384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_106 (ec26791_2686_1_381 g)

@[reducible] noncomputable def ec26791_2686_1_393 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_94 (ec26791_2686_1_379 g)

@[reducible] noncomputable def ec26791_2686_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_2686_1_94 ec26791_2686_1_378

@[reducible] noncomputable def ec26791_2686_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec26791_2686_1_106 ec26791_2686_1_380

@[reducible] noncomputable def ec26791_2786_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_3 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_2786_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_13 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec26791_2786_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec26791_2786_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_2786_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec26791_2786_1_3 g)

@[reducible] noncomputable def ec26791_2786_1_29 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_2786_1_31 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_2786_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_2786_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec26791_2786_1_10

@[reducible] noncomputable def ec26791_2786_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec26791_2786_1_18

@[reducible] noncomputable def ec26791_2786_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_8

@[reducible] noncomputable def ec26791_2786_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) ec26791_2786_1_20

@[reducible] noncomputable def ec26791_2786_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2786_1_2

@[reducible] noncomputable def ec26791_2786_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_3 g)

@[reducible] noncomputable def ec26791_2786_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_11

@[reducible] noncomputable def ec26791_2786_1_57 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_26 g)

@[reducible] noncomputable def ec26791_2786_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_44

@[reducible] noncomputable def ec26791_2786_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_49

@[reducible] noncomputable def ec26791_2786_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec26791_2786_1_42

@[reducible] noncomputable def ec26791_2786_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_70

@[reducible] noncomputable def ec26791_2786_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec26791_2786_1_71

@[reducible] noncomputable def ec26791_2786_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) (nat_lit 1) ec26791_2786_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 462937648))

@[reducible] noncomputable def ec26791_2786_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_68

@[reducible] noncomputable def ec26791_2786_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640))

@[reducible] noncomputable def ec26791_2786_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_80

@[reducible] noncomputable def ec26791_2786_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec26791_2786_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_2786_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_89

@[reducible] noncomputable def ec26791_2786_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2786_1_58

@[reducible] noncomputable def ec26791_2786_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_2786_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_96

@[reducible] noncomputable def ec26791_2786_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_101

@[reducible] noncomputable def ec26791_2786_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_65 (ec26791_2786_1_12 (ec26791_2786_1_14 g))

@[reducible] noncomputable def ec26791_2786_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_106 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_2786_1_119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_12 (ec26791_2786_1_99 g)

@[reducible] noncomputable def ec26791_2786_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_111

@[reducible] noncomputable def ec26791_2786_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_115

@[reducible] noncomputable def ec26791_2786_1_128 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) (nat_lit 1) (ec26791_2786_1_102 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49516534537951014151872315392))

@[reducible] noncomputable def ec26791_2786_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec26791_2786_1_119 g)

@[reducible] noncomputable def ec26791_2786_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_126

@[reducible] noncomputable def ec26791_2786_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_120

@[reducible] noncomputable def ec26791_2786_1_137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_118 g ec26791_2786_1_41

@[reducible] noncomputable def ec26791_2786_1_138 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_105 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Q g) ec26791_2786_1_50

@[reducible] noncomputable def ec26791_2786_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_133

@[reducible] noncomputable def ec26791_2786_1_143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_106 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2786_1_41

@[reducible] noncomputable def ec26791_2786_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_134

@[reducible] noncomputable def ec26791_2786_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_118 g ec26791_2786_1_40

@[reducible] noncomputable def ec26791_2786_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_11 ec26791_2786_1_55 ec26791_2786_1_86

@[reducible] noncomputable def ec26791_2786_1_150 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_146 g)

@[reducible] noncomputable def ec26791_2786_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_145

@[reducible] noncomputable def ec26791_2786_1_152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_65 (ec26791_2786_1_119 g)

@[reducible] noncomputable def ec26791_2786_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_139

@[reducible] noncomputable def ec26791_2786_1_154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_2786_1_143 g)

@[reducible] noncomputable def ec26791_2786_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_2786_1_137 g)

@[reducible] noncomputable def ec26791_2786_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_153

@[reducible] noncomputable def ec26791_2786_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_151

@[reducible] noncomputable def ec26791_2786_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec26791_2786_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec26791_2786_1_10 ec26791_2786_1_77 ec26791_2786_1_95

@[reducible] noncomputable def ec26791_2786_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_160

@[reducible] noncomputable def ec26791_2786_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_158

@[reducible] noncomputable def ec26791_2786_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_152 g ec26791_2786_1_55

@[reducible] noncomputable def ec26791_2786_1_169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_8) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_8 ec26791_2786_1_55 (ec26791_2786_1_128 g)

@[reducible] noncomputable def ec26791_2786_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_164

@[reducible] noncomputable def ec26791_2786_1_173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_105 ec26791_2786_1_50 (ec26791_2786_1_99 g)

@[reducible] noncomputable def ec26791_2786_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_170

@[reducible] noncomputable def ec26791_2786_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_49 ec26791_2786_1_24 ec26791_2786_1_148

@[reducible] noncomputable def ec26791_2786_1_180 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_12 (ec26791_2786_1_173 g)

@[reducible] noncomputable def ec26791_2786_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_106 ec26791_2786_1_73 (ec26791_2786_1_99 g)

@[reducible] noncomputable def ec26791_2786_1_184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_152 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec26791_2786_1_73)

@[reducible] noncomputable def ec26791_2786_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_177

@[reducible] noncomputable def ec26791_2786_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_187

@[reducible] noncomputable def ec26791_2786_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_183 g)

@[reducible] noncomputable def ec26791_2786_1_195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec26791_2786_1_184 g)

@[reducible] noncomputable def ec26791_2786_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_180 g)

@[reducible] noncomputable def ec26791_2786_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_191

@[reducible] noncomputable def ec26791_2786_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_106 (ec26791_2786_1_146 g) ec26791_2786_1_39

@[reducible] noncomputable def ec26791_2786_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec26791_2786_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec26791_2786_1_18 ec26791_2786_1_149 ec26791_2786_1_98

@[reducible] noncomputable def ec26791_2786_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_202

@[reducible] noncomputable def ec26791_2786_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_204 g)

@[reducible] noncomputable def ec26791_2786_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_211

@[reducible] noncomputable def ec26791_2786_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_217

@[reducible] noncomputable def ec26791_2786_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_219

@[reducible] noncomputable def ec26791_2786_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209

@[reducible] noncomputable def ec26791_2786_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_70 ec26791_2786_1_23 ec26791_2786_1_179

@[reducible] noncomputable def ec26791_2786_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_223

@[reducible] noncomputable def ec26791_2786_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_234

@[reducible] noncomputable def ec26791_2786_1_242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_106 (ec26791_2786_1_180 g) ec26791_2786_1_50

@[reducible] noncomputable def ec26791_2786_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_12 (ec26791_2786_1_105 (ec26791_2786_1_173 g) ec26791_2786_1_50)

@[reducible] noncomputable def ec26791_2786_1_249 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_244 g)

@[reducible] noncomputable def ec26791_2786_1_250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_242 g)

@[reducible] noncomputable def ec26791_2786_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_2786_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_2786_1_2 ec26791_2786_1_205 ec26791_2786_1_104

@[reducible] noncomputable def ec26791_2786_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec26791_2786_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec26791_2786_1_42 ec26791_2786_1_149 ec26791_2786_1_162

@[reducible] noncomputable def ec26791_2786_1_264 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_44 ec26791_2786_1_149 (ec26791_2786_1_169 g)

@[reducible] noncomputable def ec26791_2786_1_267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_174 (ec26791_2786_1_167 g)

@[reducible] noncomputable def ec26791_2786_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_80 ec26791_2786_1_27 ec26791_2786_1_230

@[reducible] noncomputable def ec26791_2786_1_277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254

@[reducible] noncomputable def ec26791_2786_1_286 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec26791_2786_1_71) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec26791_2786_1_71 (ec26791_2786_1_48 g) ec26791_2786_1_255

@[reducible] noncomputable def ec26791_2786_1_314 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)

@[reducible] noncomputable def ec26791_2786_1_349 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_65 (ec26791_2786_1_244 g) (ec26791_2786_1_204 g)

@[reducible] noncomputable def ec26791_2786_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_349 g)

@[reducible] noncomputable def ec26791_2786_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_96) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_96 ec26791_2786_1_155 ec26791_2786_1_276

@[reducible] noncomputable def ec26791_2786_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_111) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_111 (ec26791_2786_1_156 g) ec26791_2786_1_355

@[reducible] noncomputable def ec26791_2786_1_386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_225 (ec26791_2786_1_349 g)

@[reducible] noncomputable def ec26791_2786_1_388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_2786_1_386 g)

@[reducible] noncomputable def ec26791_2786_1_392 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) (nat_lit 1) (ec26791_2786_1_386 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004))

@[reducible] noncomputable def ec26791_2786_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_120 (ec26791_2786_1_29 g) (ec26791_2786_1_381 g)

@[reducible] noncomputable def ec26791_2786_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_134) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_134 (ec26791_2786_1_154 g) (ec26791_2786_1_396 g)

@[reducible] noncomputable def ec26791_2786_1_427 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_68) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_68 (ec26791_2786_1_388 g) (ec26791_2786_1_264 g)

@[reducible] noncomputable def ec26791_2786_1_431 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_89) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_89 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec26791_2786_1_427 g)

@[reducible] noncomputable def ec26791_2786_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_145) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_145 (ec26791_2786_1_25 g) (ec26791_2786_1_417 g)

@[reducible] noncomputable def ec26791_2786_1_434 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_101 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_431 g)

@[reducible] noncomputable def ec26791_2786_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) ec26791_2786_1_20) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) ec26791_2786_1_20 (ec26791_2786_1_349 g) (ec26791_2786_1_392 g)

@[reducible] noncomputable def ec26791_2786_1_439 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g)

@[reducible] noncomputable def ec26791_2786_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_115 ec26791_2786_1_35 (ec26791_2786_1_434 g)

@[reducible] noncomputable def ec26791_2786_1_446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_126 ec26791_2786_1_28 (ec26791_2786_1_443 g)

@[reducible] noncomputable def ec26791_2786_1_448 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_151) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_151 ec26791_2786_1_214 (ec26791_2786_1_432 g)

@[reducible] noncomputable def ec26791_2786_1_450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_133 (ec26791_2786_1_57 g) (ec26791_2786_1_446 g)

@[reducible] noncomputable def ec26791_2786_1_452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) ec26791_2786_1_160) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) ec26791_2786_1_160 (ec26791_2786_1_32 g) (ec26791_2786_1_448 g)

@[reducible] noncomputable def ec26791_2786_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_139) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_139 (ec26791_2786_1_3 g) (ec26791_2786_1_450 g)

@[reducible] noncomputable def ec26791_2786_1_456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)

@[reducible] noncomputable def ec26791_2786_1_468 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_153) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_153 ec26791_2786_1_36 (ec26791_2786_1_453 g)

@[reducible] noncomputable def ec26791_2786_1_472 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_158) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_158 ec26791_2786_1_30 (ec26791_2786_1_468 g)

@[reducible] noncomputable def ec26791_2786_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_164) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_164 (ec26791_2786_1_48 g) (ec26791_2786_1_472 g)

@[reducible] noncomputable def ec26791_2786_1_482 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_170 (ec26791_2786_1_354 g) (ec26791_2786_1_475 g)

@[reducible] noncomputable def ec26791_2786_1_486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_177) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_177 (ec26791_2786_1_249 g) (ec26791_2786_1_482 g)

@[reducible] noncomputable def ec26791_2786_1_489 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_187) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_187 (ec26791_2786_1_213 g) (ec26791_2786_1_486 g)

@[reducible] noncomputable def ec26791_2786_1_491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_191 (ec26791_2786_1_150 g) (ec26791_2786_1_489 g)

@[reducible] noncomputable def ec26791_2786_1_492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_202) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_202 (ec26791_2786_1_250 g) (ec26791_2786_1_491 g)

@[reducible] noncomputable def ec26791_2786_1_493 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_211) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_211 (ec26791_2786_1_197 g) (ec26791_2786_1_492 g)

@[reducible] noncomputable def ec26791_2786_1_495 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_217) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_217 (ec26791_2786_1_31 g) (ec26791_2786_1_493 g)

@[reducible] noncomputable def ec26791_2786_1_497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_219) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_219 (ec26791_2786_1_194 g) (ec26791_2786_1_495 g)

@[reducible] noncomputable def ec26791_2786_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_223) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_223 (ec26791_2786_1_184 g) (ec26791_2786_1_497 g)

@[reducible] noncomputable def ec26791_2786_1_501 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) ec26791_2786_1_234) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) ec26791_2786_1_234 (ec26791_2786_1_119 g) (ec26791_2786_1_500 g)

@[reducible] noncomputable def ec26791_2786_1_503 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)

@[reducible] noncomputable def ec26791_3356_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec26791_3356_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_3356_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_3356_1_2

@[reducible] noncomputable def ec26791_3356_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_0

@[reducible] noncomputable def ec26791_3356_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec26791_3356_1_4

@[reducible] noncomputable def ec26791_3356_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_13

@[reducible] noncomputable def ec26791_3356_1_27 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec26791_3356_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_26

@[reducible] noncomputable def ec26791_3356_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_3356_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_3356_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_31

@[reducible] noncomputable def ec26791_3356_1_38 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) (nat_lit 1) ec26791_3356_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51408))

@[reducible] noncomputable def ec26791_3356_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_37

@[reducible] noncomputable def ec26791_3356_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_41

@[reducible] noncomputable def ec26791_3356_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_42

@[reducible] noncomputable def ec26791_3356_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_43

@[reducible] noncomputable def ec26791_3356_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_48

@[reducible] noncomputable def ec26791_3356_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_49

@[reducible] noncomputable def ec26791_3356_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_51

@[reducible] noncomputable def ec26791_3356_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_22 ec26791_3356_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_3356_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_3356_1_58 g)

@[reducible] noncomputable def ec26791_3356_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_22 (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

@[reducible] noncomputable def ec26791_3356_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_3356_1_74 g)

@[reducible] noncomputable def ec26791_3356_1_84 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec26791_3356_1_4) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec26791_3356_1_4 (ec26791_3356_1_58 g) (ec26791_3356_1_27 g)

@[reducible] noncomputable def ec26791_3356_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g)

@[reducible] noncomputable def ec26791_3356_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_3356_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_3356_1_2 ec26791_3356_1_73 ec26791_3356_1_36

@[reducible] noncomputable def ec26791_3356_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_0 ec26791_3356_1_78 ec26791_3356_1_38

@[reducible] noncomputable def ec26791_3356_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101

@[reducible] noncomputable def ec26791_3356_1_118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_13 ec26791_3356_1_50 ec26791_3356_1_102

@[reducible] noncomputable def ec26791_3356_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_26 ec26791_3356_1_5 ec26791_3356_1_118

@[reducible] noncomputable def ec26791_3356_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_31 ec26791_3356_1_6 ec26791_3356_1_125

@[reducible] noncomputable def ec26791_3356_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_37 ec26791_3356_1_8 ec26791_3356_1_129

@[reducible] noncomputable def ec26791_3356_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_41) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_41 (ec26791_3356_1_82 g) ec26791_3356_1_133

@[reducible] noncomputable def ec26791_3356_1_143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_42 (ec26791_3356_1_63 g) (ec26791_3356_1_141 g)

@[reducible] noncomputable def ec26791_3356_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_43) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_43 (ec26791_3356_1_7 g) (ec26791_3356_1_143 g)

@[reducible] noncomputable def ec26791_3356_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_48 (ec26791_3356_1_9 g) (ec26791_3356_1_144 g)

@[reducible] noncomputable def ec26791_3356_1_149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_49) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_49 ec26791_3356_1_11 (ec26791_3356_1_147 g)

@[reducible] noncomputable def ec26791_3356_1_150 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) ec26791_3356_1_51) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) ec26791_3356_1_51 ec26791_3356_1_10 (ec26791_3356_1_149 g)

@[reducible] noncomputable def ec26791_3356_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)

@[reducible] noncomputable def ec26791_4046_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec74239_1292_1_9 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

theorem ec74239_1292_1_12 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_1292_1_2 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_1292_1_2 P))) (ec74239_1292_1_2 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_1292_1_2 P)

theorem ec74239_1292_1_13 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_1292_1_2 P))) (ec74239_1292_1_2 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_1292_1_12 P).2

theorem ec74239_1292_1_14 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_1292_1_2 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_1292_1_12 P).1

theorem ec74239_1292_1_29 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_1292_1_15 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_1292_1_15 P))) (ec74239_1292_1_15 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_1292_1_15 P)

theorem ec74239_1292_1_34 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_1292_1_15 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_1292_1_29 P).1

@[reducible] noncomputable def ec74239_1292_1_66 :
    Nat :=
  ec74239_1292_1_61 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_75 :
    Nat :=
  Nat.mul (nat_lit 7) ec74239_1292_1_66

@[reducible] noncomputable def ec74239_1292_1_77 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1292_1_66

@[reducible] noncomputable def ec74239_1292_1_84 :
    Nat :=
  ec74239_1292_1_61 ec74239_1292_1_17

@[reducible] noncomputable def ec74239_1292_1_88 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99999999551)) ec74239_1292_1_77

@[reducible] noncomputable def ec74239_1292_1_137 :
    Nat :=
  Nat.add ec74239_1292_1_96 ec74239_1292_1_75

@[reducible] noncomputable def ec74239_1292_1_143 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec74239_1292_1_137

theorem ec74239_1292_1_147 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145 ec74239_1292_1_25 ec74239_1292_1_145 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145

theorem ec74239_1292_1_148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1292_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145

@[reducible] noncomputable def ec74239_1292_1_167 :
    Nat :=
  Nat.add ec74239_1292_1_107 ec74239_1292_1_143

theorem ec74239_1292_1_206 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145 ec74239_1292_1_1 ec74239_1292_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145 ec74239_1292_1_1 ec74239_1292_1_116 ec74239_1292_1_70 ec74239_1292_1_147

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


