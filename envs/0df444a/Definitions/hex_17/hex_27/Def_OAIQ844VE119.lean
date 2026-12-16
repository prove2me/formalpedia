-- Prove2me | Definitions.hex_17.hex_27.Def_OAIQ844VE119
-- name    : OAIQ844VE119
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:29:50.238923+00:00
-- url     : https://prove2.me/theorems/17271681-8cc1-5741-8360-4c6677719e8b
-- title:
--   Definitions bundle OAIQ844VE119 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 199 declarations of OpenAI's Lean: 180 definitions and 19 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1012`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1018`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1019`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1034`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1215`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1239` and 140 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HighPrecisionTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HighPrecisionTransport.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportNetwork`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportNetwork.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Vojta_Geometry_Jacobian_PowerSplitting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/PowerSplitting.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE080`, `OAIQ844VE086`, `OAIQ844VE091`, `OAIQ844VE092`, `OAIQ844VE093`, `OAIQ844VE094`, `OAIQ844VE095` and `OAIQ844VE097` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE133`, `OAIQ844VE137`, `OAIQ844VE138` and `OAIQ844VE139`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d5.hex_7a.Def_OAIQ844VE080
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_07.hex_40.Def_OAIQ844VE091
import Definitions.hex_f4.hex_cc.Def_OAIQ844VE092
import Definitions.hex_98.hex_fd.Def_OAIQ844VE093
import Definitions.hex_87.hex_c8.Def_OAIQ844VE094
import Definitions.hex_0c.hex_d7.Def_OAIQ844VE095
import Definitions.hex_17.hex_e6.Def_OAIQ844VE097

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

section

/-- Vector of scaled monomial values. -/
def atom (x : S.σ → ℤ) : M S → ℤ :=
  x S.b • evalVec _ (x ∘ S.project)

end

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_3608_1_303 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_69 (ec27162_3608_1_206 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_69 (ec27162_3608_1_68 A) (ec27162_3608_1_206 A) (ec27162_3608_1_296 A B)

omit g in
theorem ec27162_3608_1_308 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_67 (ec27162_3608_1_198 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_67 (ec27162_3608_1_10 A) (ec27162_3608_1_198 A) (ec27162_3608_1_303 A B)

omit g in
theorem ec27162_3608_1_316 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_57 (ec27162_3608_1_188 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_57 (ec27162_3608_1_26 A) (ec27162_3608_1_188 A) (ec27162_3608_1_308 A B)

omit g in
theorem ec27162_3608_1_320 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_46 (ec27162_3608_1_177 A) :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_46 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_3608_1_177 A) (ec27162_3608_1_316 A B)

omit g in
theorem ec27162_3608_1_326 :
    ∀ (A B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B) ec27162_3608_1_33 ec27162_3608_1_174 :=
  fun (A B : Real) ↦ ec27162_3608_1_257 A B ec27162_3608_1_33 A ec27162_3608_1_174 (ec27162_3608_1_320 A B)

lemma card_bound : (card (M S) : ℝ) ≤ (cut A + 1) ^ card S.τ := by
  calc
    _ ≤ ((⌊cut A⌋₊ : ℝ) + 1) ^ card S.τ := by exact_mod_cast Mon.card_le S.τ ⌊cut A⌋₊
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.floor_le g.cut_nonneg) _) _

omit g in
theorem ec27162_4222_1_135 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finτ A D κ H c S))) A :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.cardτ A D κ H c S

omit g in
theorem ec27162_4222_1_149 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finσ A D κ H c S))) A :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.cardσ A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_4222_1_213 :
    Nat :=
  Nat.mul (nat_lit 184467440737095516139) ec27162_4222_1_161

omit g in
@[reducible] noncomputable def ec27162_4222_1_224 :
    Nat :=
  ec27162_4222_1_99 ec27162_4222_1_23

omit g in
@[reducible] noncomputable def ec27162_4222_1_231 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_139

omit g in
theorem ec27162_4222_1_260 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) (@Finite.of_fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finτ A D κ H c S))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.τ A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.finτ A D κ H c S))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.card_bound A D κ H c B K S g

omit g in
@[reducible] noncomputable def ec27162_4222_1_282 :
    Nat :=
  ec27162_4222_1_262 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_315 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_255

omit g in
@[reducible] noncomputable def ec27162_4222_1_331 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_4222_1_224

omit g in
@[reducible] noncomputable def ec27162_4222_1_337 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 184467440737095516138)) ec27162_4222_1_231

omit g in
@[reducible] noncomputable def ec27162_4222_1_346 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_4222_1_282

omit g in
@[reducible] noncomputable def ec27162_4222_1_386 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_288

omit g in
theorem ec27162_4222_1_391 :
    ∀ (A : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_11 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (A : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_11 A)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_11 A) (ec27162_4222_1_54 A))

omit g in
@[reducible] noncomputable def ec27162_4222_1_397 :
    Nat :=
  ec27162_4222_1_259 ec27162_4222_1_87

omit g in
@[reducible] noncomputable def ec27162_4222_1_410 :
    Nat :=
  ec27162_4222_1_261 ec27162_4222_1_92

omit g in
@[reducible] noncomputable def ec27162_4222_1_417 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99999999551)) ec27162_4222_1_347

omit g in
theorem ec27162_4222_1_418 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_404 A D κ H c S)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec27162_4222_1_404 A D κ H c S)).1

omit g in
@[reducible] noncomputable def ec27162_4222_1_419 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_4222_1_397

omit g in
@[reducible] noncomputable def ec27162_4222_1_423 :
    Nat :=
  Nat.mul (nat_lit 64) ec27162_4222_1_410

omit g in
@[reducible] noncomputable def ec27162_4222_1_425 :
    Nat :=
  ec27162_4222_1_259 ec27162_4222_1_138

omit g in
@[reducible] noncomputable def ec27162_4222_1_433 :
    Nat :=
  ec27162_4222_1_261 ec27162_4222_1_137

omit g in
@[reducible] noncomputable def ec27162_4222_1_481 :
    Nat :=
  Nat.add ec27162_4222_1_213 ec27162_4222_1_331

omit g in
@[reducible] noncomputable def ec27162_4222_1_497 :
    Nat :=
  ec27162_4222_1_490 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_511 :
    Nat :=
  ec27162_4222_1_491 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_523 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_43

omit g in
@[reducible] noncomputable def ec27162_4222_1_552 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_523

omit g in
@[reducible] noncomputable def ec27162_4222_1_556 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_84

omit g in
@[reducible] noncomputable def ec27162_4222_1_561 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_4222_1_523

omit g in
@[reducible] noncomputable def ec27162_4222_1_562 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_84

omit g in
@[reducible] noncomputable def ec27162_4222_1_583 :
    Nat :=
  ec27162_4222_1_491 ec27162_4222_1_162

omit g in
@[reducible] noncomputable def ec27162_4222_1_600 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 922337203685477580589)) ec27162_4222_1_552

omit g in
@[reducible] noncomputable def ec27162_4222_1_608 :
    Nat :=
  Nat.add ec27162_4222_1_419 ec27162_4222_1_346

omit g in
@[reducible] noncomputable def ec27162_4222_1_614 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_222

omit g in
@[reducible] noncomputable def ec27162_4222_1_624 :
    Nat :=
  Nat.add ec27162_4222_1_345 ec27162_4222_1_433

omit g in
theorem ec27162_4222_1_647 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_4222_1_409 A) (ec27162_4222_1_404 A D κ H c S))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_404 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_409 A)))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_404 A D κ H c S)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_4222_1_409 A) (ec27162_4222_1_404 A D κ H c S)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_409 A) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_409 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_404 A D κ H c S)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_4222_1_409 A) (ec27162_4222_1_404 A D κ H c S)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec27162_4222_1_409 A) (ec27162_4222_1_404 A D κ H c S)).2.2

omit g in
theorem ec27162_4222_1_650 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_4222_1_409 A) (ec27162_4222_1_404 A D κ H c S))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_404 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_409 A))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (ec27162_4222_1_647 A D κ H c S).1

omit g in
@[reducible] noncomputable def ec27162_4222_1_654 :
    Nat :=
  ec27162_4222_1_31 ec27162_4222_1_608

omit g in
@[reducible] noncomputable def ec27162_4222_1_655 :
    Nat :=
  ec27162_4222_1_9 ec27162_4222_1_624

omit g in
@[reducible] noncomputable def ec27162_4222_1_670 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_378

omit g in
@[reducible] noncomputable def ec27162_4222_1_689 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_670

omit g in
theorem ec27162_4222_1_690 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LT.lt.{0} Real Real.instLT (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_444 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_435 A)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_444 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_435 A)))))))))))))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)

omit g in
theorem ec27162_4222_1_696 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_444 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_444 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_444 A D κ H c S)).2.1 (ec27162_4222_1_418 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_700 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678

omit g in
@[reducible] noncomputable def ec27162_4222_1_701 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678

omit g in
@[reducible] noncomputable def ec27162_4222_1_710 :
    Nat :=
  ec27162_4222_1_701 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_720 :
    Nat :=
  ec27162_4222_1_700 (nat_lit 1)

omit g in
theorem ec27162_4222_1_722 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_444 A D κ H c S) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_444 A D κ H c S) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_4222_1_435 A) → @LE.le.{0} Real Real.instLE (ec27162_4222_1_435 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_444 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_435 A)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_444 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_435 A)))))))))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ (ec27162_4222_1_690 A D κ H c S).2.2.2.2

omit g in
@[reducible] noncomputable def ec27162_4222_1_745 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_4222_1_710

omit g in
@[reducible] noncomputable def ec27162_4222_1_746 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_4222_1_720

omit g in
@[reducible] noncomputable def ec27162_4222_1_747 :
    Nat :=
  ec27162_4222_1_490 ec27162_4222_1_450

omit g in
@[reducible] noncomputable def ec27162_4222_1_754 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_18

omit g in
@[reducible] noncomputable def ec27162_4222_1_761 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_18

omit g in
@[reducible] noncomputable def ec27162_4222_1_762 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_720

omit g in
@[reducible] noncomputable def ec27162_4222_1_763 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_4222_1_720

omit g in
@[reducible] noncomputable def ec27162_4222_1_779 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_69

omit g in
@[reducible] noncomputable def ec27162_4222_1_780 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_69

omit g in
@[reducible] noncomputable def ec27162_4222_1_795 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1980704062395439836202684907519)) ec27162_4222_1_762

omit g in
@[reducible] noncomputable def ec27162_4222_1_818 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_132

omit g in
@[reducible] noncomputable def ec27162_4222_1_819 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_132

omit g in
@[reducible] noncomputable def ec27162_4222_1_820 :
    Nat :=
  Nat.add ec27162_4222_1_315 ec27162_4222_1_659

omit g in
@[reducible] noncomputable def ec27162_4222_1_822 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_209

omit g in
@[reducible] noncomputable def ec27162_4222_1_823 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_818

omit g in
@[reducible] noncomputable def ec27162_4222_1_833 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_209

omit g in
@[reducible] noncomputable def ec27162_4222_1_834 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_4222_1_819

omit g in
@[reducible] noncomputable def ec27162_4222_1_847 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_273

omit g in
@[reducible] noncomputable def ec27162_4222_1_853 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_833

omit g in
@[reducible] noncomputable def ec27162_4222_1_857 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_273

omit g in
@[reducible] noncomputable def ec27162_4222_1_870 :
    Nat :=
  Nat.add ec27162_4222_1_655 ec27162_4222_1_417

omit g in
@[reducible] noncomputable def ec27162_4222_1_871 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_374

omit g in
@[reducible] noncomputable def ec27162_4222_1_874 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_374

omit g in
@[reducible] noncomputable def ec27162_4222_1_883 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_412

omit g in
@[reducible] noncomputable def ec27162_4222_1_890 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_412

omit g in
@[reducible] noncomputable def ec27162_4222_1_900 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_422

omit g in
@[reducible] noncomputable def ec27162_4222_1_904 :
    Nat :=
  Nat.mul (nat_lit 4) ec27162_4222_1_883

omit g in
@[reducible] noncomputable def ec27162_4222_1_905 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_422

omit g in
@[reducible] noncomputable def ec27162_4222_1_920 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_453

omit g in
@[reducible] noncomputable def ec27162_4222_1_925 :
    Nat :=
  Nat.add ec27162_4222_1_556 ec27162_4222_1_583

omit g in
@[reducible] noncomputable def ec27162_4222_1_929 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_453

omit g in
@[reducible] noncomputable def ec27162_4222_1_948 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_482

omit g in
@[reducible] noncomputable def ec27162_4222_1_951 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_482

omit g in
@[reducible] noncomputable def ec27162_4222_1_953 :
    Nat :=
  Nat.add ec27162_4222_1_614 ec27162_4222_1_562

omit g in
@[reducible] noncomputable def ec27162_4222_1_954 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_925

omit g in
@[reducible] noncomputable def ec27162_4222_1_956 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_514

omit g in
@[reducible] noncomputable def ec27162_4222_1_963 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_514

omit g in
@[reducible] noncomputable def ec27162_4222_1_969 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_953

omit g in
@[reducible] noncomputable def ec27162_4222_1_972 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_531

omit g in
@[reducible] noncomputable def ec27162_4222_1_979 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_531

omit g in
@[reducible] noncomputable def ec27162_4222_1_989 :
    Nat :=
  Nat.add ec27162_4222_1_689 ec27162_4222_1_561

omit g in
@[reducible] noncomputable def ec27162_4222_1_991 :
    Nat :=
  Nat.add ec27162_4222_1_747 ec27162_4222_1_511

omit g in
@[reducible] noncomputable def ec27162_4222_1_992 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_548

omit g in
@[reducible] noncomputable def ec27162_4222_1_994 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_548

omit g in
@[reducible] noncomputable def ec27162_4222_1_1001 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_595

omit g in
@[reducible] noncomputable def ec27162_4222_1_1002 :
    Nat :=
  ec27162_4222_1_671 ec27162_4222_1_604

omit g in
@[reducible] noncomputable def ec27162_4222_1_1003 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_595

omit g in
@[reducible] noncomputable def ec27162_4222_1_1005 :
    Nat :=
  ec27162_4222_1_31 ec27162_4222_1_989

omit g in
@[reducible] noncomputable def ec27162_4222_1_1007 :
    Nat :=
  ec27162_4222_1_52 ec27162_4222_1_991

omit g in
@[reducible] noncomputable def ec27162_4222_1_1010 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_612

omit g in
@[reducible] noncomputable def ec27162_4222_1_1012 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_612

omit g in
@[reducible] noncomputable def ec27162_4222_1_1015 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_4222_1_1001

omit g in
@[reducible] noncomputable def ec27162_4222_1_1018 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_633

omit g in
@[reducible] noncomputable def ec27162_4222_1_1019 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_633

omit g in
@[reducible] noncomputable def ec27162_4222_1_1034 :
    Nat :=
  ec27162_4222_1_700 ec27162_4222_1_667

omit g in
@[reducible] noncomputable def ec27162_4222_1_1035 :
    Nat :=
  ec27162_4222_1_701 ec27162_4222_1_667

omit g in
@[reducible] noncomputable def ec27162_4222_1_1102 :
    Nat :=
  Nat.add ec27162_4222_1_754 ec27162_4222_1_779

omit g in
@[reducible] noncomputable def ec27162_4222_1_1109 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1102

omit g in
@[reducible] noncomputable def ec27162_4222_1_1112 :
    Nat :=
  Nat.add ec27162_4222_1_823 ec27162_4222_1_763

omit g in
@[reducible] noncomputable def ec27162_4222_1_1117 :
    Nat :=
  ec27162_4222_1_1 ec27162_4222_1_1112

omit g in
@[reducible] noncomputable def ec27162_4222_1_1123 :
    Nat :=
  Nat.add ec27162_4222_1_822 ec27162_4222_1_834

omit g in
@[reducible] noncomputable def ec27162_4222_1_1139 :
    Nat :=
  Nat.add ec27162_4222_1_600 ec27162_4222_1_1005

omit g in
@[reducible] noncomputable def ec27162_4222_1_1143 :
    Nat :=
  Nat.add ec27162_4222_1_847 ec27162_4222_1_871

omit g in
@[reducible] noncomputable def ec27162_4222_1_1144 :
    Nat :=
  Nat.add ec27162_4222_1_956 ec27162_4222_1_761

omit g in
@[reducible] noncomputable def ec27162_4222_1_1147 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1143

omit g in
@[reducible] noncomputable def ec27162_4222_1_1149 :
    Nat :=
  Nat.add ec27162_4222_1_972 ec27162_4222_1_746

omit g in
@[reducible] noncomputable def ec27162_4222_1_1153 :
    Nat :=
  Nat.add ec27162_4222_1_745 ec27162_4222_1_972

omit g in
@[reducible] noncomputable def ec27162_4222_1_1156 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1144

omit g in
@[reducible] noncomputable def ec27162_4222_1_1159 :
    Nat :=
  Nat.add ec27162_4222_1_994 ec27162_4222_1_746

omit g in
@[reducible] noncomputable def ec27162_4222_1_1160 :
    Nat :=
  Nat.add ec27162_4222_1_874 ec27162_4222_1_900

omit g in
@[reducible] noncomputable def ec27162_4222_1_1164 :
    Nat :=
  ec27162_4222_1_10 ec27162_4222_1_1153

omit g in
@[reducible] noncomputable def ec27162_4222_1_1172 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1160

omit g in
@[reducible] noncomputable def ec27162_4222_1_1185 :
    Nat :=
  Nat.add ec27162_4222_1_904 ec27162_4222_1_929

omit g in
@[reducible] noncomputable def ec27162_4222_1_1196 :
    Nat :=
  Nat.add ec27162_4222_1_857 ec27162_4222_1_994

omit g in
@[reducible] noncomputable def ec27162_4222_1_1197 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 819199)) ec27162_4222_1_1185

omit g in
@[reducible] noncomputable def ec27162_4222_1_1204 :
    Nat :=
  Nat.add ec27162_4222_1_920 ec27162_4222_1_951

omit g in
@[reducible] noncomputable def ec27162_4222_1_1207 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1204

omit g in
@[reducible] noncomputable def ec27162_4222_1_1215 :
    Nat :=
  Nat.add ec27162_4222_1_969 ec27162_4222_1_954

omit g in
@[reducible] noncomputable def ec27162_4222_1_1216 :
    Nat :=
  Nat.add ec27162_4222_1_890 ec27162_4222_1_1010

omit g in
@[reducible] noncomputable def ec27162_4222_1_1219 :
    Nat :=
  Nat.add ec27162_4222_1_905 ec27162_4222_1_1003

omit g in
@[reducible] noncomputable def ec27162_4222_1_1221 :
    Nat :=
  Nat.add ec27162_4222_1_979 ec27162_4222_1_963

omit g in
@[reducible] noncomputable def ec27162_4222_1_1224 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1219

omit g in
@[reducible] noncomputable def ec27162_4222_1_1227 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1221

omit g in
@[reducible] noncomputable def ec27162_4222_1_1239 :
    Nat :=
  Nat.add ec27162_4222_1_780 ec27162_4222_1_1123

omit g in
@[reducible] noncomputable def ec27162_4222_1_1240 :
    Nat :=
  ec27162_4222_1_49 ec27162_4222_1_1239

omit g in
@[reducible] noncomputable def ec27162_4222_1_1241 :
    Nat :=
  Nat.add ec27162_4222_1_1019 ec27162_4222_1_1019

omit g in
@[reducible] noncomputable def ec27162_4222_1_1243 :
    Nat :=
  Nat.add ec27162_4222_1_1018 ec27162_4222_1_1034

omit g in
@[reducible] noncomputable def ec27162_4222_1_1245 :
    Nat :=
  ec27162_4222_1_37 ec27162_4222_1_1243

omit g in
@[reducible] noncomputable def ec27162_4222_1_1246 :
    Nat :=
  Nat.add ec27162_4222_1_1147 ec27162_4222_1_795

omit g in
@[reducible] noncomputable def ec27162_4222_1_1253 :
    Nat :=
  Nat.add ec27162_4222_1_853 ec27162_4222_1_1159

omit g in
@[reducible] noncomputable def ec27162_4222_1_1257 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1253

omit g in
@[reducible] noncomputable def ec27162_4222_1_1283 :
    Nat :=
  Nat.add ec27162_4222_1_1015 ec27162_4222_1_1149

omit g in
@[reducible] noncomputable def ec27162_4222_1_1284 :
    Nat :=
  Nat.add ec27162_4222_1_948 ec27162_4222_1_1196

omit g in
@[reducible] noncomputable def ec27162_4222_1_1287 :
    Nat :=
  ec27162_4222_1_40 ec27162_4222_1_1284

omit g in
@[reducible] noncomputable def ec27162_4222_1_1288 :
    Nat :=
  ec27162_4222_1_45 ec27162_4222_1_1283

omit g in
@[reducible] noncomputable def ec27162_4222_1_1299 :
    Nat :=
  Nat.add ec27162_4222_1_992 ec27162_4222_1_1216

omit g in
@[reducible] noncomputable def ec27162_4222_1_1302 :
    Nat :=
  ec27162_4222_1_5 ec27162_4222_1_1299

omit g in
@[reducible] noncomputable def ec27162_4222_1_1305 :
    Nat :=
  Nat.add ec27162_4222_1_1007 ec27162_4222_1_1215

omit g in
@[reducible] noncomputable def ec27162_4222_1_1315 :
    Nat :=
  Nat.add ec27162_4222_1_1117 ec27162_4222_1_1172

omit g in
@[reducible] noncomputable def ec27162_4222_1_1322 :
    Nat :=
  Nat.add ec27162_4222_1_1012 ec27162_4222_1_1241

omit g in
@[reducible] noncomputable def ec27162_4222_1_1323 :
    Nat :=
  ec27162_4222_1_5 ec27162_4222_1_1322

omit g in
@[reducible] noncomputable def ec27162_4222_1_1346 :
    Nat :=
  Nat.add ec27162_4222_1_1207 ec27162_4222_1_1227

omit g in
@[reducible] noncomputable def ec27162_4222_1_1347 :
    Nat :=
  Nat.add ec27162_4222_1_1257 ec27162_4222_1_1109

omit g in
@[reducible] noncomputable def ec27162_4222_1_1356 :
    Nat :=
  Nat.add ec27162_4222_1_1240 ec27162_4222_1_1197

omit g in
@[reducible] noncomputable def ec27162_4222_1_1381 :
    Nat :=
  Nat.add ec27162_4222_1_1156 ec27162_4222_1_1288

omit g in
@[reducible] noncomputable def ec27162_4222_1_1383 :
    Nat :=
  Nat.add ec27162_4222_1_1139 ec27162_4222_1_1305

omit g in
@[reducible] noncomputable def ec27162_4222_1_1390 :
    Nat :=
  Nat.add ec27162_4222_1_1224 ec27162_4222_1_1302

omit g in
@[reducible] noncomputable def ec27162_4222_1_1404 :
    Nat :=
  Nat.add ec27162_4222_1_1246 ec27162_4222_1_1315

omit g in
@[reducible] noncomputable def ec27162_4222_1_1408 :
    Nat :=
  Nat.add ec27162_4222_1_1323 ec27162_4222_1_1245

omit g in
@[reducible] noncomputable def ec27162_4222_1_1409 :
    Nat :=
  Nat.add ec27162_4222_1_1164 ec27162_4222_1_1356

omit g in
@[reducible] noncomputable def ec27162_4222_1_1450 :
    Nat :=
  Nat.add ec27162_4222_1_1229 ec27162_4222_1_1389

omit g in
@[reducible] noncomputable def ec27162_4222_1_1457 :
    Nat :=
  Nat.add ec27162_4222_1_1287 ec27162_4222_1_1390

omit g in
@[reducible] noncomputable def ec27162_4222_1_1469 :
    Nat :=
  Nat.add ec27162_4222_1_1347 ec27162_4222_1_1409

omit g in
@[reducible] noncomputable def ec27162_4222_1_1473 :
    Nat :=
  Nat.add ec27162_4222_1_1408 ec27162_4222_1_1381

omit g in
@[reducible] noncomputable def ec27162_4222_1_1494 :
    Nat :=
  Nat.add ec27162_4222_1_1346 ec27162_4222_1_1457

omit g in
@[reducible] noncomputable def ec27162_4222_1_1522 :
    Nat :=
  Nat.add ec27162_4222_1_1404 ec27162_4222_1_1494

omit g in
@[reducible] noncomputable def ec27162_4222_1_1527 :
    Nat :=
  Nat.add ec27162_4222_1_1473 ec27162_4222_1_1469

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HighPrecisionTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Leakage and height after high precision correction

Lift the correction factor of `ShiftCongruences` entrywise to integers.
Except possibly in the last rows at a node, its support is local to
that node. Counting the exceptional rows bounds the leakage. Choosing
least residues bounds the logarithmic height of the matrix.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

open ABC.Transport Hermite ABC.Decoder Transcendence.MatrixApprox Matrix Real

variable {m ν b : ℕ}

variable {G : Type} {D : ℝ}

variable [Mul G] {W : PacketSys G} {ℓ : ℕ}

/-- Correct an integral Hermite transport to simulate another, or the identity.
`D` bounds the packet dimension ratio (ambient/detected). -/
theorem correct (hm : 0 < m) (hν : 0 < ν) (hb : 0 < b) (hp : ℓ.Prime)
    (large : m ≤ ℓ)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (W p).V : ℝ) ≤ D * Fintype.card (W p).B)
    {x : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → G} (y : Fin m → G) {t₀ t : ℤ} {h l : ℝ}
    (ordinary : Good W x (fun j => y j.1) (matrix t) h l)
    (ht : (ℓ : ℤ) ∣ t₀ - t) {R₀ : Matrix (_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ℤ}
    (target : R₀ = matrix t₀ ∨ t₀ = 0 ∧ R₀ = 1) :
    ∃ R, Good W x (fun j => y j.1) R (h + (log m + log ν + b * log ℓ)) (l + D * b / ν) ∧
      red (ℓ^b) R = red (ℓ^b) R₀ := by
  obtain ⟨A, unit, band, eq⟩ := factor hp large b ht target
  have hℓ := hp.pos
  let : Fact (1 < ℓ^b) := ⟨one_lt_pow₀ hp.one_lt hb.ne'⟩
  let : NeZero (ℓ^b) := ⟨by positivity⟩
  let B : Matrix (_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ℤ := .of fun i j => ↑(A i j).val
  have redB : red (ℓ^b) B = A := by
    ext
    simp only [red_apply, B, of_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have bandB : Banded b B := by
    intro i j h off
    simp [B, band i j h off]
  refine ⟨B * matrix t, ordinary.trans ?_, by rw [red_mul, redB, eq]⟩
  apply Good.mk'
  · intro z
    rw [← redB, Matrix.isUnit_iff_isUnit_det] at unit
    apply unit.ne_zero
    have map : (red (ℓ^b) B).det = (Int.castRingHom (ZMod (ℓ^b))) B.det :=
      ((Int.castRingHom (ZMod (ℓ^b))).map_det B).symm
    rw [map, z, map_zero]
  · intro i
    have small (j) : |(B i j : ℝ)| ≤ (ℓ : ℝ)^b := by
      simp only [B, of_apply, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (A i j).val_lt.le
    refine (Finset.sum_le_sum (fun j _ => small j)).trans ?_
    rw [exp_add, exp_add, exp_nat_mul, exp_log (by positivity), exp_log (by positivity),
      exp_log (by positivity)]
    simp [_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot]
  · exact Filter.Eventually.of_forall fun p _ g => leaks hν (dim p) (fun i => g * y i) bandB

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec26791_1024_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec26791_1024_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec26791_1024_1_28 ec26791_1024_1_14 ec26791_1024_1_206

@[reducible] noncomputable def ec26791_1024_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec26791_1024_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec26791_1024_1_31 ec26791_1024_1_13 ec26791_1024_1_208

@[reducible] noncomputable def ec26791_1024_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1024_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_1024_1_19 ec26791_1024_1_14 ec26791_1024_1_210

@[reducible] noncomputable def ec26791_1024_1_255 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec26791_1024_1_7) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_18 (ec26791_1024_1_213 g) ec26791_1024_1_113

@[reducible] noncomputable def ec26791_1024_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec26791_1024_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec26791_1024_1_12 ec26791_1024_1_211 ec26791_1024_1_121

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec99356_1262_1_184 :
    Nat :=
  Nat.mul (nat_lit 10) ec99356_1262_1_166

@[reducible] noncomputable def ec99356_1262_1_234 :
    Nat :=
  Nat.mul (nat_lit 6) ec99356_1262_1_180

@[reducible] noncomputable def ec99356_1262_1_300 :
    Nat :=
  Nat.add ec99356_1262_1_194 ec99356_1262_1_197

@[reducible] noncomputable def ec99356_1262_1_303 :
    Nat :=
  Nat.add ec99356_1262_1_179 ec99356_1262_1_185

@[reducible] noncomputable def ec99356_1262_1_308 :
    Nat :=
  Nat.add ec99356_1262_1_171 ec99356_1262_1_186

@[reducible] noncomputable def ec99356_1262_1_309 :
    Nat :=
  Nat.add ec99356_1262_1_184 ec99356_1262_1_199

@[reducible] noncomputable def ec99356_1262_1_325 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec99356_1262_1_309

@[reducible] noncomputable def ec99356_1262_1_327 :
    Nat :=
  Nat.add ec99356_1262_1_234 ec99356_1262_1_241

@[reducible] noncomputable def ec99356_1262_1_380 :
    Nat :=
  Nat.add ec99356_1262_1_174 ec99356_1262_1_304

@[reducible] noncomputable def ec99356_1262_1_392 :
    Nat :=
  Nat.add ec99356_1262_1_267 ec99356_1262_1_300

theorem ec99356_1262_1_561 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 ec99356_1262_1_12 ec99356_1262_1_183 :=
  ec99356_1262_1_421 ec99356_1262_1_12 ec99356_1262_1_46 ec99356_1262_1_183 ec99356_1262_1_543

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportNetwork
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport networks at the simulation primes

The first integral transport is common to all labels. The second has
a smaller leakage allowance. At each helper its matrix must agree
with the target matrix modulo a power of the simulation prime.

After fixing the parameters, including the height `P.H`, the degree
parameters `T` and `q` grow in bounded proportion. The list length
is polynomial in `q` with an exponent that may depend on `P`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

variable (P : ProbeParameters)

attribute [local instance] s_ne_zero

/-- Simultaneously transport the target and all its helpers. -/
def NetworksExist : Prop :=
  ∀ P : ProbeParameters, ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ (T : ℕ)
    (W : PacketSys (G P.s ℤ)) (y : Fin P.σ.N → Fin P.σ.n → ℤ),
    P.σ.gamma * P.σ.n * q ≤ T →
    (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q →
    W.Strong P.σ.a q →
    (∀ j, |(y P.star j : ℝ)| ≤ exp (3 * P.H / P.K)) →
    (∀ i, i ≠ P.star → ∀ j, |(y i j : ℝ)| ≤ exp (exp (-388 * P.X) * P.H)) →
    (∀ i, i ≠ P.star → ∀ j, (P.prime i : ℤ) ^ P.s ∣ y P.star j - y i j) →
      ∃ net : Network P T W y, Fintype.card net.D ≤ q ^ e

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec74239_1292_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1292_1_51

@[reducible] noncomputable def ec74239_1292_1_67 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_1292_1_49

@[reducible] noncomputable def ec74239_1292_1_68 :
    Nat :=
  ec74239_1292_1_60 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_81 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec74239_1292_1_68

@[reducible] noncomputable def ec74239_1292_1_83 :
    Nat :=
  ec74239_1292_1_60 ec74239_1292_1_17

@[reducible] noncomputable def ec74239_1292_1_90 :
    Nat :=
  Nat.add ec74239_1292_1_83 (nat_lit 0)

@[reducible] noncomputable def ec74239_1292_1_93 :
    Nat :=
  ec74239_1292_1_60 ec74239_1292_1_39

@[reducible] noncomputable def ec74239_1292_1_96 :
    Nat :=
  Nat.mul (nat_lit 10) ec74239_1292_1_93

@[reducible] noncomputable def ec74239_1292_1_107 :
    Nat :=
  ec74239_1292_1_0 ec74239_1292_1_90

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_PowerSplitting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ α ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]

theorem normalize {Row Col : Type} [Fintype Row] [DecidableEq Col]
    {z : ι → σ → W p s K} {probe : ι → α → Matrix Row Col K}
    {first : α} {target : ι} {wd width degree radius cut : ℝ}
    {G : Matrix Col Row (WP σ s K)} {Φ : WP σ s K}
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hdeg : ∀ c r, Deg (wt p) wd (G c r))
    (hagree : ∀ i a c c', Jet (z i) width
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i a).map (C (σ := σ × Fin s))) c c'))
    (htar : ∀ c c', Jet (z target) width
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      (if c = c' then Φ else 0))
    (hw : radius + cut ≤ width) (hd : wd + radius ≤ degree) :
    OAI.NumberTheory.ABC.HasCert z probe first target degree radius := by
  unfold Low OnSupp at hlow
  push Not at hlow
  obtain ⟨m, hm, hcut⟩ := hlow
  rw [mem_support_iff] at hm
  change coeff m (shift (z target) Φ) ≠ 0 at hm
  rw [← waeval_invDeriv_self] at hm
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hm) radius
  have hw' : radius ≤ width - (Finsupp.weight (wt p)) m :=
    le_sub_iff_add_le.mpr ((add_le_add le_rfl hcut.le).trans hw)
  let H : Matrix Col Row (WP σ s K) := G.map fun g => invDeriv p m g * A
  have product (Y : Matrix Row Col K) (c c' : Col) :
      (H * Y.map (C (σ := σ × Fin s))) c c' =
        invDeriv p m ((G * Y.map (C (σ := σ × Fin s))) c c') * A := by
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm, mul_comm (G c r), Matrix.map_apply,
      ← smul_eq_C_mul (G c r), map_smul, smul_eq_C_mul, mul_assoc]
    rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · have hd' : wd - (Finsupp.weight (wt p)) m ≤ wd :=
      sub_le_self _ (weight_nonneg (wt_nonneg _) _)
    exact fun c r => ((((hdeg c r).invDeriv m).mono hd').mul ha).mono hd
  · intro i a c c'
    rw [product, product]
    exact (((hagree i a c c').invDeriv m).mono hw').mul_right _
  · intro c c'
    rw [product]
    refine ((((htar c c').invDeriv m).mono hw').mul_right _).trans ?_
    rw [Matrix.one_apply]
    split
    · exact hinv
    · rw [map_zero, zero_mul]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end


