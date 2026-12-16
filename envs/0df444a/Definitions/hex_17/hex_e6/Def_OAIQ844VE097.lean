-- Prove2me | Definitions.hex_17.hex_e6.Def_OAIQ844VE097
-- name    : OAIQ844VE097
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:24:49.746097+00:00
-- url     : https://prove2.me/theorems/17e6bd33-a7c9-5c1b-89ce-e95792e6c33e
-- title:
--   Definitions bundle OAIQ844VE097 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 102 declarations of OpenAI's Lean: 44 definitions and 58 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3521`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3857`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3971`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4392`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4714`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5329`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5782`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6062`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6241`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6394`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6437`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6698`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6723`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6776`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6861`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6970`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7300`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7358`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7480`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7673`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7710`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7720`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_7728`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_15`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1024_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_180` and 4 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE058`, `OAIQ844VE061`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE067`, `OAIQ844VE068`, `OAIQ844VE069`, `OAIQ844VE070` and `OAIQ844VE071` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE119` and `OAIQ844VE120`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_f6.hex_60.Def_OAIQ844VE061
import Definitions.hex_38.hex_24.Def_OAIQ844VE065
import Definitions.hex_96.hex_66.Def_OAIQ844VE066
import Definitions.hex_6f.hex_c5.Def_OAIQ844VE067
import Definitions.hex_f3.hex_e4.Def_OAIQ844VE068
import Definitions.hex_9e.hex_db.Def_OAIQ844VE069
import Definitions.hex_82.hex_72.Def_OAIQ844VE070
import Definitions.hex_92.hex_07.Def_OAIQ844VE071

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_144 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec27162_7006_1_23 Bool.false (nat_lit 0)

omit g in
theorem ec27162_7006_1_974 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_7006_1_88 K)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_255 H K (ec27162_7006_1_555 A D κ H c B K g) (ec27162_7006_1_80 K (ec27162_7006_1_572 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_1304 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_313 B K) ec27162_7006_1_756) (ec27162_7006_1_313 B K) Bool.false (nat_lit 1) (nat_lit 10) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec27162_7006_1_313 B K) ec27162_7006_1_756 Bool.false (nat_lit 1) (nat_lit 10) ec27162_7006_1_809

omit g in
theorem ec27162_7006_1_1589 :
    ∀ (B K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 9) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec27162_7006_1_979 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec27162_7006_1_313 B K))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27162_7006_1_979 B K) (ec27162_7006_1_313 B K) Bool.false (nat_lit 1) (nat_lit 9) (ec27162_7006_1_1304 B K)

omit g in
theorem ec27162_7006_1_1608 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_313 B K) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_979 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_313 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10))) :=
  fun (B K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_7006_1_979 B K) (ec27162_7006_1_313 B K) Bool.false (nat_lit 1) (nat_lit 10) (ec27162_7006_1_1304 B K) (@Eq.refl.{1} Bool Bool.true)).1

omit g in
theorem ec27162_8072_1_2537 :
    @Eq.{1} Real (ec27162_8072_1_1257 ec27162_8072_1_779) (@Nat.rawCast.{0} Real ec27162_8072_1_523 (nat_lit 10)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec27162_8072_1_1257 ec27162_8072_1_779) (nat_lit 10) ec27162_8072_1_523 (@ec27162_8072_1_1102 ec27162_8072_1_780 ec27162_8072_1_779 (nat_lit 10) (nat_lit 1) (nat_lit 10) ec27162_8072_1_1094 ec27162_8072_1_760 ec27162_8072_1_775 ec27162_8072_1_125)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3521 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_594 H K

omit g in
theorem ec27162_8072_1_3674 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_1603 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3681 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2277 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_3857 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3521 H K

omit g in
theorem ec27162_8072_1_3948 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3674 A D κ H c B K g

omit g in
theorem ec27162_8072_1_3951 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3681 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_3971 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3857 H K

omit g in
theorem ec27162_8072_1_4224 :
    ∀ (T : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec27162_8072_1_4216 T)) (ec27162_8072_1_4216 T) :=
  fun (T : Real) ↦ ec27162_8072_1_105 (ec27162_8072_1_4216 T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4227 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_1199 (ec27162_8072_1_4216 T)

omit g in
theorem ec27162_8072_1_4229 :
    ∀ (T : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_4216 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec27162_8072_1_4216 T) :=
  fun (T : Real) ↦ ec27162_8072_1_15 (ec27162_8072_1_4216 T)

omit g in
theorem ec27162_8072_1_4232 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3948 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4240 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3951 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4268 :
    ∀ (T : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_780 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_4161 T) ec27162_8072_1_790)) (ec27162_8072_1_4216 T) :=
  fun (T : Real) ↦ @ec27162_8072_1_997 (ec27162_8072_1_4161 T) ec27162_8072_1_790 (ec27162_8072_1_4187 T) ec27162_8072_1_790 (ec27162_8072_1_4216 T) (ec27162_8072_1_1568 T ec27162_8072_1_784 ec27162_8072_1_2537) ec27162_8072_1_948 (ec27162_8072_1_4229 T)

omit g in
theorem ec27162_8072_1_4299 :
    ∀ (T : Real), @Eq.{1} Real T (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec27162_8072_1_4161 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Real) ↦ @ec27162_8072_1_66 (ec27162_8072_1_4161 T) T ec27162_8072_1_784 ec27162_8072_1_931 (@Eq.mpr.{0} (@Eq.{1} Real (ec27162_8072_1_4161 T) (ec27162_8072_1_4161 T)) (@Eq.{1} Real (ec27162_8072_1_4161 T) (ec27162_8072_1_4161 T)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec27162_8072_1_4161 T) (ec27162_8072_1_4161 T)) (@Eq.{1} Real (ec27162_8072_1_4161 T) (ec27162_8072_1_4161 T))) (ec27162_8072_1_1291 (fun (_a : Real) ↦ @Eq.{1} Real (ec27162_8072_1_4161 T) (ec27162_8072_1_4135 T _a)) ec27162_8072_1_1602)) (@Eq.refl.{1} Real (ec27162_8072_1_4161 T)))

omit g in
@[reducible] noncomputable def ec27162_8072_1_4392 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3971 H K

omit g in
theorem ec27162_8072_1_4648 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4240 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4656 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4232 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4682 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_8072_1_74 θ) (ec27162_8072_1_4413 H K) (@And.right (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_4444 H K) (ec27162_8072_1_74 θ)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_74 θ) (ec27162_8072_1_4413 H K)) hθ) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_4444 H K) (ec27162_8072_1_74 θ) (ec27162_8072_1_796 H K) (@And.left (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_4444 H K) (ec27162_8072_1_74 θ)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_74 θ) (ec27162_8072_1_4413 H K)) hθ))

omit g in
@[reducible] noncomputable def ec27162_8072_1_4714 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4392 H K

omit g in
theorem ec27162_8072_1_4919 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_4682 H K θ hθ

omit g in
theorem ec27162_8072_1_4959 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4656 A D κ H c B K g

omit g in
theorem ec27162_8072_1_4966 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4648 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_5015 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4714 H K

omit g in
theorem ec27162_8072_1_5210 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_4919 H K θ hθ

omit g in
theorem ec27162_8072_1_5261 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4959 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5266 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_4966 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_5329 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5015 H K

omit g in
theorem ec27162_8072_1_5514 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_5210 H K θ hθ

omit g in
theorem ec27162_8072_1_5567 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5266 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5573 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5261 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_5782 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5329 H K

omit g in
theorem ec27162_8072_1_5801 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_5514 H K θ hθ

omit g in
theorem ec27162_8072_1_5880 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5567 A D κ H c B K g

omit g in
theorem ec27162_8072_1_5882 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5573 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_6062 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5782 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6115 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5776 H T

omit g in
theorem ec27162_8072_1_6161 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_5801 H K θ hθ

omit g in
theorem ec27162_8072_1_6185 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5880 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6187 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_5882 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_6241 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_6115 H T

omit g in
@[reducible] noncomputable def ec27162_8072_1_6320 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6062 H K

omit g in
theorem ec27162_8072_1_6365 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_6161 H K θ hθ

omit g in
theorem ec27162_8072_1_6379 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6187 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6381 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6185 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_6394 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6320 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6437 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_6241 H T

omit g in
theorem ec27162_8072_1_6542 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_6365 H K θ hθ

omit g in
theorem ec27162_8072_1_6569 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6379 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6571 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6381 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_6698 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_6437 H T

omit g in
@[reducible] noncomputable def ec27162_8072_1_6723 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6394 H K

omit g in
theorem ec27162_8072_1_6732 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_6542 H K θ hθ

omit g in
theorem ec27162_8072_1_6761 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6569 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6762 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6571 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_6776 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_6698 H T

omit g in
@[reducible] noncomputable def ec27162_8072_1_6861 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6723 H K

omit g in
theorem ec27162_8072_1_6930 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_6732 H K θ hθ

omit g in
theorem ec27162_8072_1_6954 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6761 A D κ H c B K g

omit g in
theorem ec27162_8072_1_6957 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6762 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_6970 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6861 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7010 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_6776 H T

omit g in
theorem ec27162_8072_1_7137 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_6930 H K θ hθ

omit g in
theorem ec27162_8072_1_7144 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6957 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7145 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_6954 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_7192 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6970 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7300 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_7010 H T

omit g in
theorem ec27162_8072_1_7319 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_7137 H K θ hθ

omit g in
theorem ec27162_8072_1_7334 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7145 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7336 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7144 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_7351 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7192 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7358 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_7300 H T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7480 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7247 H K

omit g in
theorem ec27162_8072_1_7512 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_7319 H K θ hθ

omit g in
theorem ec27162_8072_1_7526 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7334 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7528 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7336 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_7532 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7351 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7673 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7480 H K

omit g in
theorem ec27162_8072_1_7683 :
    ∀ (H K : Real) (θ : Int), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4413 H K)) :=
  fun (H K : Real) (θ : Int) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) ↦ ec27162_8072_1_7512 H K θ hθ

omit g in
theorem ec27162_8072_1_7705 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7526 A D κ H c B K g

omit g in
theorem ec27162_8072_1_7707 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_143 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_7528 A D κ H c B K g

omit g in
@[reducible] noncomputable def ec27162_8072_1_7710 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_7358 H T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7720 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_7710 H T

omit g in
@[reducible] noncomputable def ec27162_8072_1_7728 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_7720 H T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec26791_1024_1_15 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_1024_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec26791_1024_1_15 g)

@[reducible] noncomputable def ec26791_1024_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_151 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1024_1_23

@[reducible] noncomputable def ec26791_1024_1_209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec26791_1024_1_10) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1024_1_22 (ec26791_1024_1_15 g) ec26791_1024_1_134

@[reducible] noncomputable def ec26791_1024_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec26791_1024_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec26791_1024_1_2 ec26791_1024_1_16 ec26791_1024_1_114

@[reducible] noncomputable def ec26791_1024_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_1024_1_204 g)

@[reducible] noncomputable def ec26791_1024_1_215 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec26791_1024_1_213 g)

@[reducible] noncomputable def ec26791_1024_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec26791_1024_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec26791_1024_1_29 ec26791_1024_1_13 ec26791_1024_1_207

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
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

@[reducible] noncomputable def ec99356_1262_1_180 :
    Nat :=
  ec99356_1262_1_103 ec99356_1262_1_2

@[reducible] noncomputable def ec99356_1262_1_185 :
    Nat :=
  ec99356_1262_1_107 ec99356_1262_1_13

@[reducible] noncomputable def ec99356_1262_1_186 :
    Nat :=
  ec99356_1262_1_118 ec99356_1262_1_31

@[reducible] noncomputable def ec99356_1262_1_194 :
    Nat :=
  ec99356_1262_1_111 ec99356_1262_1_23

@[reducible] noncomputable def ec99356_1262_1_197 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99356_1262_1_140

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end


