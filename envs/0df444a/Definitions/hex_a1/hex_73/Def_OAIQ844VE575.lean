-- Prove2me | Definitions.hex_a1.hex_73.Def_OAIQ844VE575
-- name    : OAIQ844VE575
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:37:55.127082+00:00
-- url     : https://prove2.me/theorems/a173de3a-d795-59bc-b3da-4efb71a18b0a
-- title:
--   Definitions bundle OAIQ844VE575 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 801 declarations of OpenAI's Lean: 487 definitions and 314 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_1217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_2359_1_123` and 447 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE563` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE578` and `OAIQ844VE579`.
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

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

attribute [local instance] s_ne_zero

variable {P : ProbeParameters}

theorem ec86419_1889_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec86419_1889_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_21 (ec86419_1889_1_243 P)

theorem ec86419_1889_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec86419_1889_1_241 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec86419_1889_1_241 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_23 (ec86419_1889_1_241 P)

theorem ec86419_1889_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec86419_1889_1_240 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec86419_1889_1_240 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_23 (ec86419_1889_1_240 P)

theorem ec86419_1889_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec86419_1889_1_268 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_21 (ec86419_1889_1_268 P)

theorem ec86419_1889_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec86419_1889_1_296 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec86419_1889_1_296 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_23 (ec86419_1889_1_296 P)

theorem ec86419_1889_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec86419_1889_1_298 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec86419_1889_1_298 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_23 (ec86419_1889_1_298 P)

theorem ec86419_1889_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec86419_1889_1_198 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec86419_1889_1_20 (ec86419_1889_1_198 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_90 ec86419_1889_1_102 (@Eq.mpr.{0} (@Eq.{1} Real (ec86419_1889_1_198 P) (ec86419_1889_1_198 P)) (@Eq.{1} Real (ec86419_1889_1_198 P) (ec86419_1889_1_198 P)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec86419_1889_1_198 P) (ec86419_1889_1_198 P)) (@Eq.{1} Real (ec86419_1889_1_198 P) (ec86419_1889_1_198 P))) (ec86419_1889_1_134 (fun (_a : Real) ↦ @Eq.{1} Real (ec86419_1889_1_198 P) (ec86419_1889_1_169 P _a)) ec86419_1889_1_162)) (@Eq.refl.{1} Real (ec86419_1889_1_198 P)))

theorem ec86419_1889_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec86419_1889_1_190 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec86419_1889_1_20 (ec86419_1889_1_190 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_90 ec86419_1889_1_102 (@Eq.mpr.{0} (@Eq.{1} Real (ec86419_1889_1_190 P) (ec86419_1889_1_190 P)) (@Eq.{1} Real (ec86419_1889_1_190 P) (ec86419_1889_1_190 P)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec86419_1889_1_190 P) (ec86419_1889_1_190 P)) (@Eq.{1} Real (ec86419_1889_1_190 P) (ec86419_1889_1_190 P))) (ec86419_1889_1_134 (fun (_a : Real) ↦ @Eq.{1} Real (ec86419_1889_1_190 P) (ec86419_1889_1_170 P _a)) ec86419_1889_1_162)) (@Eq.refl.{1} Real (ec86419_1889_1_190 P)))

theorem ec86419_1889_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec86419_1889_1_25)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec86419_1889_1_25))))) (ec86419_1889_1_198 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec86419_1889_1_25)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec86419_1889_1_25))))) (ec86419_1889_1_229 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec86419_1889_1_25))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec86419_1889_1_25 (ec86419_1889_1_198 P) (ec86419_1889_1_229 P) (@Mathlib.Tactic.Ring.Common.inv_mul.{0} Real ec86419_1889_1_25 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_90 ec86419_1889_1_94 (ec86419_1889_1_113 P) ec86419_1889_1_98 (ec86419_1889_1_229 P) (@Eq.refl.{1} Real (ec86419_1889_1_113 P)) (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec86419_1889_1_143 (nat_lit 1) ec86419_1889_1_73 (@Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec86419_1889_1_65 ec86419_1889_1_143 (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec86419_1889_1_51 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing)) ec86419_1889_1_94 (nat_lit 0) (nat_lit 1) (@Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec86419_1889_1_65 ec86419_1889_1_94 (nat_lit 1) ec86419_1889_1_96)))) (@Eq.rec.{0, 1} Real (ec86419_1889_1_229 P) (fun (x : Real) (h : @Eq.{1} Real (ec86419_1889_1_229 P) x) ↦ @Eq.{1} Real (ec86419_1889_1_36 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec86419_1889_1_25))))) ec86419_1889_1_98 x) (ec86419_1889_1_229 P)) (@ec86419_1889_1_7 ec86419_1889_1_98 ec86419_1889_1_94 ec86419_1889_1_94 (ec86419_1889_1_113 P) ec86419_1889_1_90 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec86419_1889_1_100 ec86419_1889_1_98 ec86419_1889_1_94) (nat_lit 1) ec86419_1889_1_81 (@ec86419_1889_1_110 ec86419_1889_1_98 ec86419_1889_1_94 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec86419_1889_1_108 (@Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec86419_1889_1_73 (nat_lit 1)) ec86419_1889_1_96 (@Eq.refl.{1} Nat (nat_lit 1))))) (ec86419_1889_1_229 P) (@Eq.symm.{1} Real (ec86419_1889_1_229 P) (ec86419_1889_1_229 P) (@Eq.mpr.{0} (@Eq.{1} Real (ec86419_1889_1_229 P) (ec86419_1889_1_229 P)) (@Eq.{1} Real (ec86419_1889_1_229 P) (ec86419_1889_1_229 P)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec86419_1889_1_229 P) (ec86419_1889_1_229 P)) (@Eq.{1} Real (ec86419_1889_1_229 P) (ec86419_1889_1_229 P))) (ec86419_1889_1_134 (fun (_a : Real) ↦ @Eq.{1} Real (ec86419_1889_1_229 P) (ec86419_1889_1_207 P _a)) ec86419_1889_1_162)) (@Eq.refl.{1} Real (ec86419_1889_1_229 P))))))

theorem ec86419_1889_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_217 P) (ec86419_1889_1_142 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Mathlib.Tactic.Ring.of_eq.{1} Real (ec86419_1889_1_217 P) (ec86419_1889_1_142 P) (ec86419_1889_1_296 P) (@ec86419_1889_1_12 ec86419_1889_1_116 (ec86419_1889_1_99 ec86419_1889_1_97 ec86419_1889_1_91) (ec86419_1889_1_158 P) (ec86419_1889_1_298 P) (ec86419_1889_1_296 P) (@ec86419_1889_1_4 ec86419_1889_1_116 (nat_lit 2) (@ec86419_1889_1_66 ec86419_1889_1_116 (nat_lit 2) (@Eq.refl.{1} Real (ec86419_1889_1_2 (ec86419_1889_1_13 ec86419_1889_1_62 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0))))))) (@ec86419_1889_1_49 (ec86419_1889_1_141 P) (ec86419_1889_1_240 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_242 P) (ec86419_1889_1_298 P) (@ec86419_1889_1_12 ec86419_1889_1_112 (ec86419_1889_1_99 ec86419_1889_1_95 ec86419_1889_1_91) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec86419_1889_1_243 P) (ec86419_1889_1_240 P) (@ec86419_1889_1_4 ec86419_1889_1_112 (nat_lit 10) (@ec86419_1889_1_66 ec86419_1889_1_112 (nat_lit 10) (@Eq.refl.{1} Real (ec86419_1889_1_29 (ec86419_1889_1_24 ec86419_1889_1_62 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8))))))) (ec86419_1889_1_365 P) (@ec86419_1889_1_10 ec86419_1889_1_95 ec86419_1889_1_91 (ec86419_1889_1_243 P) (ec86419_1889_1_240 P) ec86419_1889_1_91 (ec86419_1889_1_240 P) (@ec86419_1889_1_26 ec86419_1889_1_95 (ec86419_1889_1_190 P) ec86419_1889_1_91 (ec86419_1889_1_197 P) ec86419_1889_1_91 (ec86419_1889_1_240 P) (ec86419_1889_1_160 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_90 ec86419_1889_1_292) (ec86419_1889_1_11 ec86419_1889_1_95) (ec86419_1889_1_249 P)) (ec86419_1889_1_247 P) (ec86419_1889_1_249 P))) (ec86419_1889_1_364 P) (@ec86419_1889_1_45 (ec86419_1889_1_240 P) (ec86419_1889_1_242 P) (ec86419_1889_1_268 P) (ec86419_1889_1_298 P) (ec86419_1889_1_394 P) (@ec86419_1889_1_10 (ec86419_1889_1_197 P) ec86419_1889_1_91 (ec86419_1889_1_268 P) (ec86419_1889_1_298 P) ec86419_1889_1_91 (ec86419_1889_1_298 P) (@ec86419_1889_1_26 (ec86419_1889_1_197 P) (ec86419_1889_1_229 P) ec86419_1889_1_91 (ec86419_1889_1_271 P) ec86419_1889_1_91 (ec86419_1889_1_298 P) (@ec86419_1889_1_19 ec86419_1889_1_95 (ec86419_1889_1_229 P) (ec86419_1889_1_228 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_90 (ec86419_1889_1_160 (ec86419_1889_1_113 P) ec86419_1889_1_90 ec86419_1889_1_292)) (ec86419_1889_1_11 (ec86419_1889_1_197 P)) (ec86419_1889_1_304 P)) (ec86419_1889_1_270 P) (ec86419_1889_1_304 P)))) (@ec86419_1889_1_10 ec86419_1889_1_97 ec86419_1889_1_91 (ec86419_1889_1_298 P) (ec86419_1889_1_296 P) ec86419_1889_1_91 (ec86419_1889_1_296 P) (@ec86419_1889_1_26 ec86419_1889_1_97 (ec86419_1889_1_271 P) ec86419_1889_1_91 (ec86419_1889_1_272 P) ec86419_1889_1_91 (ec86419_1889_1_296 P) (@ec86419_1889_1_105 (ec86419_1889_1_228 P) (ec86419_1889_1_230 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_90 (@ec86419_1889_1_105 ec86419_1889_1_95 ec86419_1889_1_93 (ec86419_1889_1_113 P) ec86419_1889_1_90 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec86419_1889_1_100 ec86419_1889_1_97 ec86419_1889_1_95) (nat_lit 20) ec86419_1889_1_81 (@ec86419_1889_1_110 ec86419_1889_1_97 ec86419_1889_1_95 (nat_lit 2) (nat_lit 10) (nat_lit 20) ec86419_1889_1_108 (ec86419_1889_1_88 (nat_lit 2)) ec86419_1889_1_92 ec86419_1889_1_6)))) (ec86419_1889_1_11 ec86419_1889_1_97) (ec86419_1889_1_303 P)) (ec86419_1889_1_21 (ec86419_1889_1_298 P)) (ec86419_1889_1_303 P))) (@ec86419_1889_1_49 (ec86419_1889_1_109 P) (ec86419_1889_1_241 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_242 P) (ec86419_1889_1_296 P) (@ec86419_1889_1_12 ec86419_1889_1_71 (ec86419_1889_1_99 ec86419_1889_1_93 ec86419_1889_1_91) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec86419_1889_1_243 P) (ec86419_1889_1_241 P) (@ec86419_1889_1_4 ec86419_1889_1_71 (nat_lit 20) (@ec86419_1889_1_66 ec86419_1889_1_71 (nat_lit 20) (@Eq.refl.{1} Real (ec86419_1889_1_30 (ec86419_1889_1_5 ec86419_1889_1_62 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 18))))))) (ec86419_1889_1_365 P) (@ec86419_1889_1_10 ec86419_1889_1_93 ec86419_1889_1_91 (ec86419_1889_1_243 P) (ec86419_1889_1_241 P) ec86419_1889_1_91 (ec86419_1889_1_241 P) (@ec86419_1889_1_26 ec86419_1889_1_93 (ec86419_1889_1_190 P) ec86419_1889_1_91 (ec86419_1889_1_192 P) ec86419_1889_1_91 (ec86419_1889_1_241 P) (ec86419_1889_1_157 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_90 ec86419_1889_1_293) (ec86419_1889_1_11 ec86419_1889_1_93) (ec86419_1889_1_248 P)) (ec86419_1889_1_247 P) (ec86419_1889_1_248 P))) (ec86419_1889_1_364 P) (@ec86419_1889_1_45 (ec86419_1889_1_241 P) (ec86419_1889_1_242 P) (ec86419_1889_1_268 P) (ec86419_1889_1_296 P) (ec86419_1889_1_394 P) (@ec86419_1889_1_10 (ec86419_1889_1_192 P) ec86419_1889_1_91 (ec86419_1889_1_268 P) (ec86419_1889_1_296 P) ec86419_1889_1_91 (ec86419_1889_1_296 P) (@ec86419_1889_1_26 (ec86419_1889_1_192 P) (ec86419_1889_1_229 P) ec86419_1889_1_91 (ec86419_1889_1_272 P) ec86419_1889_1_91 (ec86419_1889_1_296 P) (@ec86419_1889_1_19 ec86419_1889_1_93 (ec86419_1889_1_229 P) (ec86419_1889_1_230 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_90 (ec86419_1889_1_157 (ec86419_1889_1_113 P) ec86419_1889_1_90 ec86419_1889_1_293)) (ec86419_1889_1_11 (ec86419_1889_1_192 P)) (ec86419_1889_1_303 P)) (ec86419_1889_1_270 P) (ec86419_1889_1_303 P))))

theorem ec86419_1889_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec86419_1889_1_217 P) (ec86419_1889_1_142 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @le_of_eq.{0} Real Real.instPreorder (ec86419_1889_1_217 P) (ec86419_1889_1_142 P) (ec86419_1889_1_416 P)

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

theorem ec86419_2359_1_22 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec86419_2359_1_51 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.1

theorem ec86419_2359_1_55 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

theorem ec86419_2359_1_56 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) n)) (@LT.lt.{0} Real Real.instLT (ec86419_2359_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) n)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec86419_2359_1_19 P)

theorem ec86419_2359_1_85 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_2359_1_19 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_2359_1_19 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_19 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_2359_1_19 P) → @LE.le.{0} Real Real.instLE (ec86419_2359_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec86419_2359_1_19 P)

@[reducible] noncomputable def ec86419_2359_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_96

@[reducible] noncomputable def ec86419_2359_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_96

@[reducible] noncomputable def ec86419_2359_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_66

@[reducible] noncomputable def ec86419_2359_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_77

@[reducible] noncomputable def ec86419_2359_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_82

@[reducible] noncomputable def ec86419_2359_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_73

@[reducible] noncomputable def ec86419_2359_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_82

@[reducible] noncomputable def ec86419_2359_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_73

@[reducible] noncomputable def ec86419_2359_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_98

@[reducible] noncomputable def ec86419_2359_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_77

@[reducible] noncomputable def ec86419_2359_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_98

@[reducible] noncomputable def ec86419_2359_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_90

@[reducible] noncomputable def ec86419_2359_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_66

@[reducible] noncomputable def ec86419_2359_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_90

@[reducible] noncomputable def ec86419_2359_1_143 :
    Nat :=
  ec86419_2359_1_124 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_148 :
    Nat :=
  ec86419_2359_1_116 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_149 :
    Nat :=
  ec86419_2359_1_112 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_150 :
    Nat :=
  ec86419_2359_1_129 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_151 :
    Nat :=
  ec86419_2359_1_120 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_153 :
    Nat :=
  ec86419_2359_1_104 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_154 :
    Nat :=
  ec86419_2359_1_107 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_155 :
    Nat :=
  ec86419_2359_1_115 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_159 :
    Nat :=
  ec86419_2359_1_122 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_162 :
    Nat :=
  ec86419_2359_1_106 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_164 :
    Nat :=
  ec86419_2359_1_126 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_170 :
    Nat :=
  ec86419_2359_1_117 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_173 :
    Nat :=
  ec86419_2359_1_108 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_175 :
    Nat :=
  ec86419_2359_1_123 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_171

@[reducible] noncomputable def ec86419_2359_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_137

@[reducible] noncomputable def ec86419_2359_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_147

@[reducible] noncomputable def ec86419_2359_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_132

@[reducible] noncomputable def ec86419_2359_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_172

@[reducible] noncomputable def ec86419_2359_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_157

@[reducible] noncomputable def ec86419_2359_1_190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_156

@[reducible] noncomputable def ec86419_2359_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_171

@[reducible] noncomputable def ec86419_2359_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_172

@[reducible] noncomputable def ec86419_2359_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_141

@[reducible] noncomputable def ec86419_2359_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_160

@[reducible] noncomputable def ec86419_2359_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_165

@[reducible] noncomputable def ec86419_2359_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_200 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_201 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_152

@[reducible] noncomputable def ec86419_2359_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_157

@[reducible] noncomputable def ec86419_2359_1_204 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_146

@[reducible] noncomputable def ec86419_2359_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_146

@[reducible] noncomputable def ec86419_2359_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_137

@[reducible] noncomputable def ec86419_2359_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_165

@[reducible] noncomputable def ec86419_2359_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_160

@[reducible] noncomputable def ec86419_2359_1_211 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_132

@[reducible] noncomputable def ec86419_2359_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_141

@[reducible] noncomputable def ec86419_2359_1_215 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_136

@[reducible] noncomputable def ec86419_2359_1_218 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_219 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_156

@[reducible] noncomputable def ec86419_2359_1_220 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_147

@[reducible] noncomputable def ec86419_2359_1_221 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_136

@[reducible] noncomputable def ec86419_2359_1_223 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_152

@[reducible] noncomputable def ec86419_2359_1_225 :
    Nat :=
  ec86419_2359_1_179 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_226 :
    Nat :=
  ec86419_2359_1_190 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_228 :
    Nat :=
  ec86419_2359_1_117 ec86419_2359_1_30

@[reducible] noncomputable def ec86419_2359_1_230 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_148

@[reducible] noncomputable def ec86419_2359_1_231 :
    Nat :=
  Nat.add ec86419_2359_1_164 (nat_lit 0)

@[reducible] noncomputable def ec86419_2359_1_232 :
    Nat :=
  ec86419_2359_1_122 ec86419_2359_1_8

theorem ec86419_2359_1_233 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_158), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 s ec86419_2359_1_158 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_234 :
    Nat :=
  ec86419_2359_1_212 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_235 :
    Nat :=
  ec86419_2359_1_115 ec86419_2359_1_30

theorem ec86419_2359_1_237 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_146) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec86419_2359_1_146 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec86419_2359_1_146

@[reducible] noncomputable def ec86419_2359_1_239 :
    Nat :=
  ec86419_2359_1_123 ec86419_2359_1_11

@[reducible] noncomputable def ec86419_2359_1_240 :
    Nat :=
  Nat.mul (nat_lit 70) ec86419_2359_1_162

theorem ec86419_2359_1_242 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_146) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec86419_2359_1_146

theorem ec86419_2359_1_243 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_146) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec86419_2359_1_146

theorem ec86419_2359_1_244 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_145) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1056212) ec86419_2359_1_145 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1056212) ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_245 :
    Nat :=
  ec86419_2359_1_223 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_246 :
    Nat :=
  ec86419_2359_1_104 ec86419_2359_1_49

theorem ec86419_2359_1_247 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_158) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec86419_2359_1_158 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_248 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_170

@[reducible] noncomputable def ec86419_2359_1_249 :
    Nat :=
  Nat.mul (nat_lit 197141504) ec86419_2359_1_143

@[reducible] noncomputable def ec86419_2359_1_250 :
    Nat :=
  ec86419_2359_1_191 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_251 :
    Nat :=
  ec86419_2359_1_207 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_252 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_150

theorem ec86419_2359_1_254 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_256 :
    Nat :=
  ec86419_2359_1_215 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_257 :
    Nat :=
  ec86419_2359_1_129 ec86419_2359_1_2

@[reducible] noncomputable def ec86419_2359_1_258 :
    Nat :=
  ec86419_2359_1_201 (nat_lit 1)

theorem ec86419_2359_1_260 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_145 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1056212) ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_261 :
    Nat :=
  ec86419_2359_1_187 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_262 :
    Nat :=
  ec86419_2359_1_116 ec86419_2359_1_37

theorem ec86419_2359_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_265 :
    Nat :=
  ec86419_2359_1_197 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_266 :
    Nat :=
  ec86419_2359_1_208 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_267 :
    Nat :=
  ec86419_2359_1_199 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_268 :
    Nat :=
  ec86419_2359_1_221 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_269 :
    Nat :=
  ec86419_2359_1_192 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_270 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec86419_2359_1_149

@[reducible] noncomputable def ec86419_2359_1_271 :
    Nat :=
  ec86419_2359_1_220 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_272 :
    Nat :=
  ec86419_2359_1_219 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_273 :
    Nat :=
  ec86419_2359_1_180 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_274 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec86419_2359_1_155

@[reducible] noncomputable def ec86419_2359_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_151

@[reducible] noncomputable def ec86419_2359_1_276 :
    Nat :=
  ec86419_2359_1_193 (nat_lit 1)

theorem ec86419_2359_1_277 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_145 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1056212) ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_278 :
    Nat :=
  ec86419_2359_1_181 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_279 :
    Nat :=
  ec86419_2359_1_206 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_281 :
    Nat :=
  ec86419_2359_1_198 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_282 :
    Nat :=
  ec86419_2359_1_200 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_283 :
    Nat :=
  ec86419_2359_1_183 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_284 :
    Nat :=
  Nat.mul (nat_lit 1345823744) ec86419_2359_1_175

theorem ec86419_2359_1_285 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1056212) ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_286 :
    Nat :=
  ec86419_2359_1_106 ec86419_2359_1_49

@[reducible] noncomputable def ec86419_2359_1_287 :
    Nat :=
  ec86419_2359_1_126 ec86419_2359_1_27

@[reducible] noncomputable def ec86419_2359_1_290 :
    Nat :=
  ec86419_2359_1_202 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_291 :
    Nat :=
  ec86419_2359_1_204 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_292 :
    Nat :=
  ec86419_2359_1_205 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_293 :
    Nat :=
  ec86419_2359_1_184 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_294 :
    Nat :=
  ec86419_2359_1_218 (nat_lit 1)

theorem ec86419_2359_1_296 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_145), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 s ec86419_2359_1_145 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1056212) ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_297 :
    Nat :=
  ec86419_2359_1_120 ec86419_2359_1_11

@[reducible] noncomputable def ec86419_2359_1_300 :
    Nat :=
  ec86419_2359_1_124 ec86419_2359_1_2

@[reducible] noncomputable def ec86419_2359_1_301 :
    Nat :=
  ec86419_2359_1_108 ec86419_2359_1_8

theorem ec86419_2359_1_303 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_146) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec86419_2359_1_146

@[reducible] noncomputable def ec86419_2359_1_304 :
    Nat :=
  ec86419_2359_1_189 (nat_lit 1)

theorem ec86419_2359_1_305 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_146), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 s ec86419_2359_1_146 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec86419_2359_1_146

@[reducible] noncomputable def ec86419_2359_1_306 :
    Nat :=
  ec86419_2359_1_211 (nat_lit 1)

theorem ec86419_2359_1_309 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_311 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_295

@[reducible] noncomputable def ec86419_2359_1_312 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_229

@[reducible] noncomputable def ec86419_2359_1_313 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_229

@[reducible] noncomputable def ec86419_2359_1_315 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_295

@[reducible] noncomputable def ec86419_2359_1_316 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_253

@[reducible] noncomputable def ec86419_2359_1_317 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_253

@[reducible] noncomputable def ec86419_2359_1_318 :
    Nat :=
  Nat.mul (nat_lit 2) ec86419_2359_1_287

@[reducible] noncomputable def ec86419_2359_1_320 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec86419_2359_1_265

@[reducible] noncomputable def ec86419_2359_1_321 :
    Nat :=
  ec86419_2359_1_212 ec86419_2359_1_33

@[reducible] noncomputable def ec86419_2359_1_325 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec86419_2359_1_306

@[reducible] noncomputable def ec86419_2359_1_327 :
    Nat :=
  ec86419_2359_1_205 ec86419_2359_1_45

@[reducible] noncomputable def ec86419_2359_1_328 :
    Nat :=
  ec86419_2359_1_221 ec86419_2359_1_31

@[reducible] noncomputable def ec86419_2359_1_329 :
    Nat :=
  ec86419_2359_1_193 ec86419_2359_1_33

@[reducible] noncomputable def ec86419_2359_1_330 :
    Nat :=
  Nat.mul (nat_lit 69) ec86419_2359_1_272

@[reducible] noncomputable def ec86419_2359_1_331 :
    Nat :=
  ec86419_2359_1_208 ec86419_2359_1_1

@[reducible] noncomputable def ec86419_2359_1_333 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_246

@[reducible] noncomputable def ec86419_2359_1_334 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec86419_2359_1_250

@[reducible] noncomputable def ec86419_2359_1_335 :
    Nat :=
  ec86419_2359_1_218 ec86419_2359_1_32

@[reducible] noncomputable def ec86419_2359_1_336 :
    Nat :=
  ec86419_2359_1_187 ec86419_2359_1_43

@[reducible] noncomputable def ec86419_2359_1_338 :
    Nat :=
  ec86419_2359_1_207 ec86419_2359_1_48

@[reducible] noncomputable def ec86419_2359_1_342 :
    Nat :=
  Nat.mul (nat_lit 197141504) ec86419_2359_1_304

@[reducible] noncomputable def ec86419_2359_1_343 :
    Nat :=
  ec86419_2359_1_317 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_345 :
    Nat :=
  ec86419_2359_1_223 ec86419_2359_1_50

@[reducible] noncomputable def ec86419_2359_1_346 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec86419_2359_1_273

@[reducible] noncomputable def ec86419_2359_1_347 :
    Nat :=
  ec86419_2359_1_315 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_348 :
    Nat :=
  ec86419_2359_1_192 ec86419_2359_1_43

@[reducible] noncomputable def ec86419_2359_1_350 :
    Nat :=
  Nat.mul (nat_lit 7) ec86419_2359_1_291

@[reducible] noncomputable def ec86419_2359_1_353 :
    Nat :=
  Nat.mul (nat_lit 193545) ec86419_2359_1_281

@[reducible] noncomputable def ec86419_2359_1_354 :
    Nat :=
  Nat.mul (nat_lit 3519) ec86419_2359_1_245

@[reducible] noncomputable def ec86419_2359_1_355 :
    Nat :=
  Nat.mul (nat_lit 263925) ec86419_2359_1_294

@[reducible] noncomputable def ec86419_2359_1_361 :
    Nat :=
  Nat.mul (nat_lit 3519) ec86419_2359_1_225

@[reducible] noncomputable def ec86419_2359_1_362 :
    Nat :=
  Nat.mul (nat_lit 263925) ec86419_2359_1_267

@[reducible] noncomputable def ec86419_2359_1_363 :
    Nat :=
  Nat.mul (nat_lit 3519) ec86419_2359_1_261

@[reducible] noncomputable def ec86419_2359_1_364 :
    Nat :=
  ec86419_2359_1_202 ec86419_2359_1_21

@[reducible] noncomputable def ec86419_2359_1_365 :
    Nat :=
  Nat.mul (nat_lit 197141504) ec86419_2359_1_290

@[reducible] noncomputable def ec86419_2359_1_366 :
    Nat :=
  Nat.mul (nat_lit 1345823744) ec86419_2359_1_265

@[reducible] noncomputable def ec86419_2359_1_367 :
    Nat :=
  Nat.mul (nat_lit 20493) ec86419_2359_1_256

@[reducible] noncomputable def ec86419_2359_1_371 :
    Nat :=
  ec86419_2359_1_316 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_372 :
    Nat :=
  ec86419_2359_1_190 ec86419_2359_1_42

@[reducible] noncomputable def ec86419_2359_1_373 :
    Nat :=
  ec86419_2359_1_211 ec86419_2359_1_23

@[reducible] noncomputable def ec86419_2359_1_374 :
    Nat :=
  ec86419_2359_1_189 ec86419_2359_1_21

@[reducible] noncomputable def ec86419_2359_1_375 :
    Nat :=
  ec86419_2359_1_181 ec86419_2359_1_35

@[reducible] noncomputable def ec86419_2359_1_376 :
    Nat :=
  Nat.mul (nat_lit 193545) ec86419_2359_1_276

@[reducible] noncomputable def ec86419_2359_1_377 :
    Nat :=
  ec86419_2359_1_219 ec86419_2359_1_42

@[reducible] noncomputable def ec86419_2359_1_378 :
    Nat :=
  ec86419_2359_1_179 ec86419_2359_1_34

@[reducible] noncomputable def ec86419_2359_1_380 :
    Nat :=
  ec86419_2359_1_206 ec86419_2359_1_35

@[reducible] noncomputable def ec86419_2359_1_382 :
    Nat :=
  ec86419_2359_1_180 ec86419_2359_1_14

@[reducible] noncomputable def ec86419_2359_1_384 :
    Nat :=
  ec86419_2359_1_204 ec86419_2359_1_45

@[reducible] noncomputable def ec86419_2359_1_385 :
    Nat :=
  Nat.mul (nat_lit 1319401) ec86419_2359_1_266

@[reducible] noncomputable def ec86419_2359_1_386 :
    Nat :=
  ec86419_2359_1_199 ec86419_2359_1_32

@[reducible] noncomputable def ec86419_2359_1_387 :
    Nat :=
  ec86419_2359_1_312 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_389 :
    Nat :=
  Nat.mul (nat_lit 3519) ec86419_2359_1_282

@[reducible] noncomputable def ec86419_2359_1_390 :
    Nat :=
  ec86419_2359_1_313 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_392 :
    Nat :=
  Nat.mul (nat_lit 69) ec86419_2359_1_271

@[reducible] noncomputable def ec86419_2359_1_393 :
    Nat :=
  ec86419_2359_1_215 ec86419_2359_1_31

@[reducible] noncomputable def ec86419_2359_1_394 :
    Nat :=
  Nat.mul (nat_lit 7) ec86419_2359_1_292

@[reducible] noncomputable def ec86419_2359_1_396 :
    Nat :=
  ec86419_2359_1_220 ec86419_2359_1_25

@[reducible] noncomputable def ec86419_2359_1_398 :
    Nat :=
  Nat.mul (nat_lit 3519) ec86419_2359_1_279

@[reducible] noncomputable def ec86419_2359_1_399 :
    Nat :=
  ec86419_2359_1_201 ec86419_2359_1_50

@[reducible] noncomputable def ec86419_2359_1_400 :
    Nat :=
  ec86419_2359_1_183 ec86419_2359_1_25

@[reducible] noncomputable def ec86419_2359_1_402 :
    Nat :=
  Nat.mul (nat_lit 404685) ec86419_2359_1_293

@[reducible] noncomputable def ec86419_2359_1_403 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec86419_2359_1_251

@[reducible] noncomputable def ec86419_2359_1_406 :
    Nat :=
  ec86419_2359_1_197 ec86419_2359_1_1

@[reducible] noncomputable def ec86419_2359_1_408 :
    Nat :=
  ec86419_2359_1_200 ec86419_2359_1_34

@[reducible] noncomputable def ec86419_2359_1_409 :
    Nat :=
  ec86419_2359_1_311 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_412 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_232

@[reducible] noncomputable def ec86419_2359_1_414 :
    Nat :=
  Nat.mul (nat_lit 5) ec86419_2359_1_239

@[reducible] noncomputable def ec86419_2359_1_415 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 206150143)) ec86419_2359_1_248

@[reducible] noncomputable def ec86419_2359_1_417 :
    Nat → Nat :=
  Nat.add ec86419_2359_1_362

@[reducible] noncomputable def ec86419_2359_1_418 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1345823743)) ec86419_2359_1_275

@[reducible] noncomputable def ec86419_2359_1_420 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec86419_2359_1_230

@[reducible] noncomputable def ec86419_2359_1_421 :
    Nat → Nat :=
  Nat.add ec86419_2359_1_361

@[reducible] noncomputable def ec86419_2359_1_422 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 197141503)) ec86419_2359_1_252

@[reducible] noncomputable def ec86419_2359_1_424 :
    Nat :=
  ec86419_2359_1_219 ec86419_2359_1_93

@[reducible] noncomputable def ec86419_2359_1_425 :
    Nat :=
  ec86419_2359_1_193 ec86419_2359_1_62

@[reducible] noncomputable def ec86419_2359_1_426 :
    Nat :=
  Nat.mul (nat_lit 69) ec86419_2359_1_409

@[reducible] noncomputable def ec86419_2359_1_427 :
    Nat :=
  Nat.mul (nat_lit 220) ec86419_2359_1_380

@[reducible] noncomputable def ec86419_2359_1_428 :
    Nat :=
  ec86419_2359_1_215 ec86419_2359_1_101

@[reducible] noncomputable def ec86419_2359_1_429 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_348

@[reducible] noncomputable def ec86419_2359_1_430 :
    Nat :=
  ec86419_2359_1_187 ec86419_2359_1_75

@[reducible] noncomputable def ec86419_2359_1_431 :
    Nat :=
  ec86419_2359_1_316 ec86419_2359_1_13

@[reducible] noncomputable def ec86419_2359_1_432 :
    Nat :=
  Nat.mul (nat_lit 61479) ec86419_2359_1_409

@[reducible] noncomputable def ec86419_2359_1_433 :
    Nat :=
  Nat.mul (nat_lit 7) ec86419_2359_1_387

@[reducible] noncomputable def ec86419_2359_1_434 :
    Nat :=
  ec86419_2359_1_190 ec86419_2359_1_93

@[reducible] noncomputable def ec86419_2359_1_435 :
    Nat :=
  ec86419_2359_1_207 ec86419_2359_1_83

@[reducible] noncomputable def ec86419_2359_1_436 :
    Nat :=
  ec86419_2359_1_189 ec86419_2359_1_87

@[reducible] noncomputable def ec86419_2359_1_437 :
    Nat :=
  ec86419_2359_1_183 ec86419_2359_1_80

@[reducible] noncomputable def ec86419_2359_1_438 :
    Nat :=
  ec86419_2359_1_220 ec86419_2359_1_80

@[reducible] noncomputable def ec86419_2359_1_441 :
    Nat :=
  ec86419_2359_1_179 ec86419_2359_1_65

@[reducible] noncomputable def ec86419_2359_1_442 :
    Nat :=
  ec86419_2359_1_206 ec86419_2359_1_70

@[reducible] noncomputable def ec86419_2359_1_443 :
    Nat :=
  Nat.mul (nat_lit 64) ec86419_2359_1_335

@[reducible] noncomputable def ec86419_2359_1_444 :
    Nat :=
  ec86419_2359_1_181 ec86419_2359_1_70

@[reducible] noncomputable def ec86419_2359_1_445 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_372

@[reducible] noncomputable def ec86419_2359_1_446 :
    Nat :=
  ec86419_2359_1_180 ec86419_2359_1_69

@[reducible] noncomputable def ec86419_2359_1_447 :
    Nat :=
  Nat.mul (nat_lit 594) ec86419_2359_1_396

@[reducible] noncomputable def ec86419_2359_1_448 :
    Nat :=
  ec86419_2359_1_191 ec86419_2359_1_69

@[reducible] noncomputable def ec86419_2359_1_449 :
    Nat :=
  ec86419_2359_1_311 ec86419_2359_1_28

@[reducible] noncomputable def ec86419_2359_1_450 :
    Nat :=
  ec86419_2359_1_198 ec86419_2359_1_83

@[reducible] noncomputable def ec86419_2359_1_451 :
    Nat :=
  ec86419_2359_1_192 ec86419_2359_1_75

@[reducible] noncomputable def ec86419_2359_1_452 :
    Nat :=
  ec86419_2359_1_223 ec86419_2359_1_78

@[reducible] noncomputable def ec86419_2359_1_453 :
    Nat :=
  ec86419_2359_1_317 ec86419_2359_1_13

@[reducible] noncomputable def ec86419_2359_1_454 :
    Nat :=
  ec86419_2359_1_208 ec86419_2359_1_63

@[reducible] noncomputable def ec86419_2359_1_455 :
    Nat :=
  Nat.mul (nat_lit 10) ec86419_2359_1_384

@[reducible] noncomputable def ec86419_2359_1_456 :
    Nat :=
  ec86419_2359_1_201 ec86419_2359_1_78

@[reducible] noncomputable def ec86419_2359_1_457 :
    Nat :=
  ec86419_2359_1_221 ec86419_2359_1_101

@[reducible] noncomputable def ec86419_2359_1_458 :
    Nat :=
  ec86419_2359_1_212 ec86419_2359_1_62

@[reducible] noncomputable def ec86419_2359_1_459 :
    Nat :=
  Nat.mul (nat_lit 7) ec86419_2359_1_371

@[reducible] noncomputable def ec86419_2359_1_460 :
    Nat :=
  ec86419_2359_1_205 ec86419_2359_1_81

@[reducible] noncomputable def ec86419_2359_1_461 :
    Nat :=
  ec86419_2359_1_312 ec86419_2359_1_5

@[reducible] noncomputable def ec86419_2359_1_462 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_408

@[reducible] noncomputable def ec86419_2359_1_463 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_400

@[reducible] noncomputable def ec86419_2359_1_464 :
    Nat :=
  ec86419_2359_1_200 ec86419_2359_1_65

@[reducible] noncomputable def ec86419_2359_1_465 :
    Nat :=
  ec86419_2359_1_184 ec86419_2359_1_61

@[reducible] noncomputable def ec86419_2359_1_466 :
    Nat :=
  ec86419_2359_1_199 ec86419_2359_1_88

@[reducible] noncomputable def ec86419_2359_1_467 :
    Nat :=
  ec86419_2359_1_197 ec86419_2359_1_63

@[reducible] noncomputable def ec86419_2359_1_469 :
    Nat :=
  ec86419_2359_1_211 ec86419_2359_1_61

@[reducible] noncomputable def ec86419_2359_1_470 :
    Nat :=
  Nat.mul (nat_lit 193545) ec86419_2359_1_343

@[reducible] noncomputable def ec86419_2359_1_471 :
    Nat :=
  ec86419_2359_1_204 ec86419_2359_1_81

@[reducible] noncomputable def ec86419_2359_1_474 :
    Nat :=
  ec86419_2359_1_315 ec86419_2359_1_28

@[reducible] noncomputable def ec86419_2359_1_475 :
    Nat :=
  Nat.mul (nat_lit 230) ec86419_2359_1_336

@[reducible] noncomputable def ec86419_2359_1_476 :
    Nat :=
  Nat.mul (nat_lit 263925) ec86419_2359_1_390

@[reducible] noncomputable def ec86419_2359_1_477 :
    Nat :=
  ec86419_2359_1_313 ec86419_2359_1_5

@[reducible] noncomputable def ec86419_2359_1_478 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_371

@[reducible] noncomputable def ec86419_2359_1_479 :
    Nat :=
  ec86419_2359_1_218 ec86419_2359_1_88

@[reducible] noncomputable def ec86419_2359_1_480 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_375

theorem ec86419_2359_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_2359_1_19 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) ec86419_2359_1_76)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) ec86419_2359_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec86419_2359_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_19 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_2359_1_19 P) → @LE.le.{0} Real Real.instLE (ec86419_2359_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) ec86419_2359_1_76) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_2359_1_85 P ec86419_2359_1_76 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec86419_2359_1_482 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_468

@[reducible] noncomputable def ec86419_2359_1_485 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_468

theorem ec86419_2359_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) ec86419_2359_1_92)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec86419_2359_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_19 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_2359_1_85 P ec86419_2359_1_92 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec86419_2359_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) ec86419_2359_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec86419_2359_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_19 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_2359_1_481 P).2.1

theorem ec86419_2359_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) ec86419_2359_1_99)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec86419_2359_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_19 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_2359_1_85 P ec86419_2359_1_99 (@Eq.refl.{1} Bool Bool.true)).2.2.1

@[reducible] noncomputable def ec86419_2359_1_489 :
    Nat :=
  ec86419_2359_1_482 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_490 :
    Nat :=
  Nat.mul (nat_lit 10) ec86419_2359_1_471

@[reducible] noncomputable def ec86419_2359_1_491 :
    Nat :=
  ec86419_2359_1_315 ec86419_2359_1_68

@[reducible] noncomputable def ec86419_2359_1_492 :
    Nat :=
  Nat.mul (nat_lit 300) ec86419_2359_1_452

@[reducible] noncomputable def ec86419_2359_1_494 :
    Nat :=
  Nat.add ec86419_2359_1_453 (nat_lit 0)

@[reducible] noncomputable def ec86419_2359_1_495 :
    Nat :=
  ec86419_2359_1_313 ec86419_2359_1_91

@[reducible] noncomputable def ec86419_2359_1_496 :
    Nat :=
  ec86419_2359_1_312 ec86419_2359_1_91

@[reducible] noncomputable def ec86419_2359_1_497 :
    Nat :=
  Nat.mul (nat_lit 64) ec86419_2359_1_461

@[reducible] noncomputable def ec86419_2359_1_498 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_456

@[reducible] noncomputable def ec86419_2359_1_499 :
    Nat :=
  Nat.mul (nat_lit 64) ec86419_2359_1_435

@[reducible] noncomputable def ec86419_2359_1_500 :
    Nat :=
  Nat.mul (nat_lit 65536) ec86419_2359_1_454

@[reducible] noncomputable def ec86419_2359_1_501 :
    Nat :=
  ec86419_2359_1_485 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_502 :
    Nat :=
  Nat.mul (nat_lit 65536) ec86419_2359_1_465

@[reducible] noncomputable def ec86419_2359_1_503 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_437

@[reducible] noncomputable def ec86419_2359_1_504 :
    Nat :=
  ec86419_2359_1_311 ec86419_2359_1_68

@[reducible] noncomputable def ec86419_2359_1_505 :
    Nat :=
  Nat.mul (nat_lit 65536) ec86419_2359_1_450

@[reducible] noncomputable def ec86419_2359_1_506 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_2359_1_428

@[reducible] noncomputable def ec86419_2359_1_507 :
    Nat :=
  Nat.mul (nat_lit 320) ec86419_2359_1_467

@[reducible] noncomputable def ec86419_2359_1_508 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_464

@[reducible] noncomputable def ec86419_2359_1_509 :
    Nat :=
  Nat.mul (nat_lit 128) ec86419_2359_1_469

@[reducible] noncomputable def ec86419_2359_1_512 :
    Nat :=
  Nat.mul (nat_lit 12800) ec86419_2359_1_457

@[reducible] noncomputable def ec86419_2359_1_513 :
    Nat :=
  Nat.mul (nat_lit 64) ec86419_2359_1_479

@[reducible] noncomputable def ec86419_2359_1_514 :
    Nat :=
  Nat.mul (nat_lit 64) ec86419_2359_1_458

@[reducible] noncomputable def ec86419_2359_1_516 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_441

@[reducible] noncomputable def ec86419_2359_1_517 :
    Nat :=
  ec86419_2359_1_316 ec86419_2359_1_72

@[reducible] noncomputable def ec86419_2359_1_520 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_493

@[reducible] noncomputable def ec86419_2359_1_521 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1906777)) ec86419_2359_1_478

@[reducible] noncomputable def ec86419_2359_1_523 :
    Nat :=
  ec86419_2359_1_312 ec86419_2359_1_168

@[reducible] noncomputable def ec86419_2359_1_524 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_501

@[reducible] noncomputable def ec86419_2359_1_528 :
    Nat :=
  ec86419_2359_1_485 ec86419_2359_1_20

@[reducible] noncomputable def ec86419_2359_1_529 :
    Nat :=
  ec86419_2359_1_317 ec86419_2359_1_169

@[reducible] noncomputable def ec86419_2359_1_530 :
    Nat :=
  Nat.mul (nat_lit 10) ec86419_2359_1_496

@[reducible] noncomputable def ec86419_2359_1_532 :
    Nat :=
  Nat.mul (nat_lit 70) ec86419_2359_1_501

@[reducible] noncomputable def ec86419_2359_1_533 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec86419_2359_1_489

@[reducible] noncomputable def ec86419_2359_1_534 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_2359_1_504

@[reducible] noncomputable def ec86419_2359_1_535 :
    Nat :=
  ec86419_2359_1_315 ec86419_2359_1_131

@[reducible] noncomputable def ec86419_2359_1_536 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_491

@[reducible] noncomputable def ec86419_2359_1_537 :
    Nat :=
  ec86419_2359_1_311 ec86419_2359_1_131

@[reducible] noncomputable def ec86419_2359_1_538 :
    Nat :=
  Nat.add ec86419_2359_1_173 ec86419_2359_1_301

@[reducible] noncomputable def ec86419_2359_1_539 :
    Nat :=
  ec86419_2359_1_482 ec86419_2359_1_20

@[reducible] noncomputable def ec86419_2359_1_541 :
    Nat :=
  ec86419_2359_1_316 ec86419_2359_1_169

@[reducible] noncomputable def ec86419_2359_1_542 :
    Nat :=
  ec86419_2359_1_313 ec86419_2359_1_168

@[reducible] noncomputable def ec86419_2359_1_543 :
    Nat :=
  ec86419_2359_1_520 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_544 :
    Nat :=
  Nat.mul (nat_lit 64) ec86419_2359_1_517

@[reducible] noncomputable def ec86419_2359_1_545 :
    Nat :=
  ec86419_2359_1_6 ec86419_2359_1_494

@[reducible] noncomputable def ec86419_2359_1_546 :
    Nat :=
  Nat.mul (nat_lit 4) ec86419_2359_1_528

@[reducible] noncomputable def ec86419_2359_1_547 :
    Nat :=
  Nat.mul (nat_lit 64) ec86419_2359_1_541

@[reducible] noncomputable def ec86419_2359_1_548 :
    Nat :=
  Nat.add ec86419_2359_1_270 ec86419_2359_1_262

@[reducible] noncomputable def ec86419_2359_1_549 :
    Nat :=
  Nat.mul (nat_lit 70) ec86419_2359_1_543

@[reducible] noncomputable def ec86419_2359_1_551 :
    Nat :=
  Nat.add ec86419_2359_1_300 ec86419_2359_1_249

@[reducible] noncomputable def ec86419_2359_1_553 :
    Nat :=
  ec86419_2359_1_520 ec86419_2359_1_26

@[reducible] noncomputable def ec86419_2359_1_554 :
    Nat :=
  Nat.add ec86419_2359_1_235 ec86419_2359_1_274

@[reducible] noncomputable def ec86419_2359_1_555 :
    Nat :=
  Nat.mul (nat_lit 10) ec86419_2359_1_529

@[reducible] noncomputable def ec86419_2359_1_556 :
    Nat :=
  ec86419_2359_1_482 ec86419_2359_1_102

@[reducible] noncomputable def ec86419_2359_1_557 :
    Nat :=
  Nat.mul (nat_lit 6400) ec86419_2359_1_535

@[reducible] noncomputable def ec86419_2359_1_559 :
    Nat :=
  Nat.add ec86419_2359_1_318 ec86419_2359_1_154

@[reducible] noncomputable def ec86419_2359_1_562 :
    Nat :=
  ec86419_2359_1_485 ec86419_2359_1_102

@[reducible] noncomputable def ec86419_2359_1_563 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_539

@[reducible] noncomputable def ec86419_2359_1_564 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_543

@[reducible] noncomputable def ec86419_2359_1_572 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 117597993469898391551929)) ec86419_2359_1_524

@[reducible] noncomputable def ec86419_2359_1_581 :
    Nat :=
  ec86419_2359_1_482 ec86419_2359_1_142

@[reducible] noncomputable def ec86419_2359_1_583 :
    Nat :=
  ec86419_2359_1_520 ec86419_2359_1_84

@[reducible] noncomputable def ec86419_2359_1_585 :
    Nat :=
  ec86419_2359_1_485 ec86419_2359_1_142

@[reducible] noncomputable def ec86419_2359_1_586 :
    Nat :=
  Nat.mul (nat_lit 3) ec86419_2359_1_553

@[reducible] noncomputable def ec86419_2359_1_589 :
    Nat :=
  Nat.add ec86419_2359_1_414 ec86419_2359_1_284

theorem ec86419_2359_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg.{0} Real Real.instNeg (ec86419_2359_1_568 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_568 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec86419_2359_1_568 P)

@[reducible] noncomputable def ec86419_2359_1_593 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 470391973879593566207789)) ec86419_2359_1_564

@[reducible] noncomputable def ec86419_2359_1_603 :
    Nat :=
  ec86419_2359_1_520 ec86419_2359_1_166

@[reducible] noncomputable def ec86419_2359_1_607 :
    Nat :=
  Nat.add ec86419_2359_1_373 ec86419_2359_1_325

@[reducible] noncomputable def ec86419_2359_1_611 :
    Nat :=
  Nat.add ec86419_2359_1_331 ec86419_2359_1_320

@[reducible] noncomputable def ec86419_2359_1_614 :
    Nat :=
  ec86419_2359_1_485 ec86419_2359_1_298

@[reducible] noncomputable def ec86419_2359_1_619 :
    Nat :=
  Nat.add ec86419_2359_1_342 ec86419_2359_1_364

@[reducible] noncomputable def ec86419_2359_1_620 :
    Nat :=
  Nat.add ec86419_2359_1_338 ec86419_2359_1_403

theorem ec86419_2359_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec86419_2359_1_606 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec86419_2359_1_606 P))) (ec86419_2359_1_606 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec86419_2359_1_606 P)

theorem ec86419_2359_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_77 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)

theorem ec86419_2359_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P) ec86419_2359_1_77 (ec86419_2359_1_522 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)

theorem ec86419_2359_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_77 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)

theorem ec86419_2359_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec86419_2359_1_606 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_2359_1_622 P).1

theorem ec86419_2359_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec86419_2359_1_606 P))) (ec86419_2359_1_606 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_2359_1_622 P).2

@[reducible] noncomputable def ec86419_2359_1_638 :
    Nat :=
  Nat.add ec86419_2359_1_382 ec86419_2359_1_446

@[reducible] noncomputable def ec86419_2359_1_639 :
    Nat :=
  ec86419_2359_1_485 ec86419_2359_1_349

@[reducible] noncomputable def ec86419_2359_1_642 :
    Nat :=
  ec86419_2359_1_417 ec86419_2359_1_443

theorem ec86419_2359_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_634 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_634 P)

@[reducible] noncomputable def ec86419_2359_1_644 :
    Nat :=
  Nat.add ec86419_2359_1_377 ec86419_2359_1_434

@[reducible] noncomputable def ec86419_2359_1_645 :
    Nat :=
  Nat.add ec86419_2359_1_441 ec86419_2359_1_408

@[reducible] noncomputable def ec86419_2359_1_647 :
    Nat :=
  ec86419_2359_1_520 ec86419_2359_1_280

@[reducible] noncomputable def ec86419_2359_1_648 :
    Nat :=
  Nat.add ec86419_2359_1_392 ec86419_2359_1_463

@[reducible] noncomputable def ec86419_2359_1_650 :
    Nat :=
  Nat.add ec86419_2359_1_436 ec86419_2359_1_374

@[reducible] noncomputable def ec86419_2359_1_651 :
    Nat :=
  Nat.add ec86419_2359_1_471 ec86419_2359_1_327

@[reducible] noncomputable def ec86419_2359_1_653 :
    Nat :=
  Nat.add ec86419_2359_1_378 ec86419_2359_1_464

@[reducible] noncomputable def ec86419_2359_1_655 :
    Nat :=
  Nat.add ec86419_2359_1_346 ec86419_2359_1_448

@[reducible] noncomputable def ec86419_2359_1_657 :
    Nat :=
  Nat.add ec86419_2359_1_425 ec86419_2359_1_321

@[reducible] noncomputable def ec86419_2359_1_658 :
    Nat :=
  ec86419_2359_1_421 ec86419_2359_1_462

@[reducible] noncomputable def ec86419_2359_1_660 :
    Nat :=
  Nat.add ec86419_2359_1_398 ec86419_2359_1_480

@[reducible] noncomputable def ec86419_2359_1_661 :
    Nat :=
  Nat.add ec86419_2359_1_466 ec86419_2359_1_335

@[reducible] noncomputable def ec86419_2359_1_663 :
    Nat :=
  Nat.add ec86419_2359_1_363 ec86419_2359_1_429

@[reducible] noncomputable def ec86419_2359_1_664 :
    Nat :=
  Nat.add ec86419_2359_1_386 ec86419_2359_1_479

@[reducible] noncomputable def ec86419_2359_1_665 :
    Nat :=
  Nat.add ec86419_2359_1_455 ec86419_2359_1_394

@[reducible] noncomputable def ec86419_2359_1_666 :
    Nat :=
  Nat.add ec86419_2359_1_330 ec86419_2359_1_445

@[reducible] noncomputable def ec86419_2359_1_670 :
    Nat :=
  Nat.add ec86419_2359_1_460 ec86419_2359_1_327

@[reducible] noncomputable def ec86419_2359_1_671 :
    Nat :=
  ec86419_2359_1_482 ec86419_2359_1_349

@[reducible] noncomputable def ec86419_2359_1_675 :
    Nat :=
  Nat.add ec86419_2359_1_353 ec86419_2359_1_499

@[reducible] noncomputable def ec86419_2359_1_676 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_639

@[reducible] noncomputable def ec86419_2359_1_677 :
    Nat :=
  ec86419_2359_1_421 ec86419_2359_1_508

@[reducible] noncomputable def ec86419_2359_1_680 :
    Nat :=
  ec86419_2359_1_520 ec86419_2359_1_323

@[reducible] noncomputable def ec86419_2359_1_681 :
    Nat :=
  ec86419_2359_1_417 ec86419_2359_1_513

@[reducible] noncomputable def ec86419_2359_1_683 :
    Nat :=
  Nat.add ec86419_2359_1_427 ec86419_2359_1_444

@[reducible] noncomputable def ec86419_2359_1_684 :
    Nat :=
  Nat.add ec86419_2359_1_506 ec86419_2359_1_328

@[reducible] noncomputable def ec86419_2359_1_685 :
    Nat :=
  Nat.add ec86419_2359_1_367 ec86419_2359_1_512

@[reducible] noncomputable def ec86419_2359_1_686 :
    Nat :=
  Nat.add ec86419_2359_1_385 ec86419_2359_1_507

@[reducible] noncomputable def ec86419_2359_1_688 :
    Nat :=
  Nat.add ec86419_2359_1_475 ec86419_2359_1_451

@[reducible] noncomputable def ec86419_2359_1_690 :
    Nat :=
  Nat.add ec86419_2359_1_354 ec86419_2359_1_498

@[reducible] noncomputable def ec86419_2359_1_691 :
    Nat :=
  Nat.add ec86419_2359_1_402 ec86419_2359_1_509

@[reducible] noncomputable def ec86419_2359_1_693 :
    Nat :=
  Nat.add ec86419_2359_1_490 ec86419_2359_1_394

@[reducible] noncomputable def ec86419_2359_1_696 :
    Nat :=
  Nat.add ec86419_2359_1_376 ec86419_2359_1_514

@[reducible] noncomputable def ec86419_2359_1_697 :
    Nat :=
  Nat.add ec86419_2359_1_492 ec86419_2359_1_399

theorem ec86419_2359_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec86419_2359_1_594) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec86419_2359_1_594 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec86419_2359_1_700 :
    Nat :=
  ec86419_2359_1_46 ec86419_2359_1_657

@[reducible] noncomputable def ec86419_2359_1_701 :
    Nat :=
  ec86419_2359_1_46 ec86419_2359_1_664

@[reducible] noncomputable def ec86419_2359_1_702 :
    Nat :=
  ec86419_2359_1_46 ec86419_2359_1_661

@[reducible] noncomputable def ec86419_2359_1_703 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_679

@[reducible] noncomputable def ec86419_2359_1_704 :
    Nat :=
  ec86419_2359_1_16 ec86419_2359_1_651

@[reducible] noncomputable def ec86419_2359_1_705 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_679

@[reducible] noncomputable def ec86419_2359_1_706 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 229)) ec86419_2359_1_663

@[reducible] noncomputable def ec86419_2359_1_707 :
    Nat :=
  ec86419_2359_1_29 ec86419_2359_1_645

@[reducible] noncomputable def ec86419_2359_1_708 :
    Nat :=
  ec86419_2359_1_16 ec86419_2359_1_670

@[reducible] noncomputable def ec86419_2359_1_709 :
    Nat :=
  ec86419_2359_1_29 ec86419_2359_1_653

@[reducible] noncomputable def ec86419_2359_1_710 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_644

@[reducible] noncomputable def ec86419_2359_1_711 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec86419_2359_1_648

@[reducible] noncomputable def ec86419_2359_1_712 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 219)) ec86419_2359_1_660

@[reducible] noncomputable def ec86419_2359_1_713 :
    Nat :=
  Nat.add ec86419_2359_1_412 ec86419_2359_1_538

@[reducible] noncomputable def ec86419_2359_1_714 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_680

@[reducible] noncomputable def ec86419_2359_1_715 :
    Nat :=
  ec86419_2359_1_703 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_718 :
    Nat :=
  ec86419_2359_1_705 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_719 :
    Nat :=
  Nat.add ec86419_2359_1_447 ec86419_2359_1_503

@[reducible] noncomputable def ec86419_2359_1_721 :
    Nat :=
  Nat.add ec86419_2359_1_476 ec86419_2359_1_497

@[reducible] noncomputable def ec86419_2359_1_722 :
    Nat :=
  Nat.add ec86419_2359_1_477 ec86419_2359_1_495

@[reducible] noncomputable def ec86419_2359_1_724 :
    Nat :=
  ec86419_2359_1_520 ec86419_2359_1_439

@[reducible] noncomputable def ec86419_2359_1_726 :
    Nat :=
  ec86419_2359_1_36 ec86419_2359_1_686

@[reducible] noncomputable def ec86419_2359_1_727 :
    Nat :=
  ec86419_2359_1_29 ec86419_2359_1_688

@[reducible] noncomputable def ec86419_2359_1_728 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec86419_2359_1_690

@[reducible] noncomputable def ec86419_2359_1_729 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec86419_2359_1_684

@[reducible] noncomputable def ec86419_2359_1_730 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec86419_2359_1_685

@[reducible] noncomputable def ec86419_2359_1_731 :
    Nat :=
  ec86419_2359_1_29 ec86419_2359_1_697

@[reducible] noncomputable def ec86419_2359_1_732 :
    Nat :=
  ec86419_2359_1_36 ec86419_2359_1_691

@[reducible] noncomputable def ec86419_2359_1_733 :
    Nat :=
  ec86419_2359_1_36 ec86419_2359_1_675

@[reducible] noncomputable def ec86419_2359_1_734 :
    Nat :=
  ec86419_2359_1_29 ec86419_2359_1_683

@[reducible] noncomputable def ec86419_2359_1_738 :
    Nat :=
  Nat.add ec86419_2359_1_433 ec86419_2359_1_530

@[reducible] noncomputable def ec86419_2359_1_740 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_7

@[reducible] noncomputable def ec86419_2359_1_741 :
    Nat :=
  Nat.mul (nat_lit 69) ec86419_2359_1_718

@[reducible] noncomputable def ec86419_2359_1_742 :
    Nat :=
  Nat.add ec86419_2359_1_426 ec86419_2359_1_536

@[reducible] noncomputable def ec86419_2359_1_743 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_715

@[reducible] noncomputable def ec86419_2359_1_745 :
    Nat :=
  Nat.add ec86419_2359_1_470 ec86419_2359_1_544

@[reducible] noncomputable def ec86419_2359_1_747 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_7

@[reducible] noncomputable def ec86419_2359_1_748 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_719

@[reducible] noncomputable def ec86419_2359_1_750 :
    Nat :=
  ec86419_2359_1_16 ec86419_2359_1_721

@[reducible] noncomputable def ec86419_2359_1_752 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_89

@[reducible] noncomputable def ec86419_2359_1_753 :
    Nat :=
  Nat.add ec86419_2359_1_432 ec86419_2359_1_557

@[reducible] noncomputable def ec86419_2359_1_755 :
    Nat :=
  Nat.add ec86419_2359_1_555 ec86419_2359_1_459

@[reducible] noncomputable def ec86419_2359_1_757 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_89

@[reducible] noncomputable def ec86419_2359_1_758 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 422210)) ec86419_2359_1_743

@[reducible] noncomputable def ec86419_2359_1_759 :
    Nat :=
  ec86419_2359_1_16 ec86419_2359_1_745

@[reducible] noncomputable def ec86419_2359_1_760 :
    Nat :=
  ec86419_2359_1_46 ec86419_2359_1_738

@[reducible] noncomputable def ec86419_2359_1_763 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec86419_2359_1_742

theorem ec86419_2359_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_2359_1_94 P) ec86419_2359_1_324) (ec86419_2359_1_94 P) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec86419_2359_1_94 P) ec86419_2359_1_324 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec86419_2359_1_209 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

@[reducible] noncomputable def ec86419_2359_1_768 :
    Nat :=
  Nat.mul (nat_lit 594) ec86419_2359_1_757

@[reducible] noncomputable def ec86419_2359_1_770 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_752

@[reducible] noncomputable def ec86419_2359_1_772 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_176

@[reducible] noncomputable def ec86419_2359_1_773 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_176

@[reducible] noncomputable def ec86419_2359_1_775 :
    Nat :=
  Nat.add ec86419_2359_1_534 ec86419_2359_1_537

@[reducible] noncomputable def ec86419_2359_1_777 :
    Nat :=
  Nat.mul (nat_lit 8) ec86419_2359_1_752

@[reducible] noncomputable def ec86419_2359_1_779 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_753

@[reducible] noncomputable def ec86419_2359_1_781 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec86419_2359_1_755

@[reducible] noncomputable def ec86419_2359_1_784 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_264

@[reducible] noncomputable def ec86419_2359_1_787 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_264

@[reducible] noncomputable def ec86419_2359_1_795 :
    Nat :=
  Nat.add ec86419_2359_1_563 ec86419_2359_1_532

@[reducible] noncomputable def ec86419_2359_1_804 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_326

@[reducible] noncomputable def ec86419_2359_1_805 :
    Nat :=
  Nat.add ec86419_2359_1_500 ec86419_2359_1_611

@[reducible] noncomputable def ec86419_2359_1_807 :
    Nat :=
  Nat.add ec86419_2359_1_505 ec86419_2359_1_620

@[reducible] noncomputable def ec86419_2359_1_808 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_326

@[reducible] noncomputable def ec86419_2359_1_810 :
    Nat :=
  Nat.add ec86419_2359_1_502 ec86419_2359_1_607

theorem ec86419_2359_1_817 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 ec86419_2359_1_136 ec86419_2359_1_739 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739

theorem ec86419_2359_1_818 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_146 d) :=
  ec86419_2359_1_243 ec86419_2359_1_735

theorem ec86419_2359_1_820 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739

theorem ec86419_2359_1_821 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739

theorem ec86419_2359_1_822 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_146 d) :=
  ec86419_2359_1_242 ec86419_2359_1_735

theorem ec86419_2359_1_824 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735 ec86419_2359_1_146 ec86419_2359_1_735 :=
  ec86419_2359_1_305 ec86419_2359_1_735

theorem ec86419_2359_1_825 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739

theorem ec86419_2359_1_826 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735 d t :=
  ec86419_2359_1_303 ec86419_2359_1_735

theorem ec86419_2359_1_829 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_816 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_816

@[reducible] noncomputable def ec86419_2359_1_830 :
    Nat :=
  Nat.add ec86419_2359_1_556 ec86419_2359_1_585

theorem ec86419_2359_1_831 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_819 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_819 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_819

theorem ec86419_2359_1_832 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_816 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_816 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_816

theorem ec86419_2359_1_834 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_816

@[reducible] noncomputable def ec86419_2359_1_835 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_472

@[reducible] noncomputable def ec86419_2359_1_840 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_472

@[reducible] noncomputable def ec86419_2359_1_844 :
    Nat :=
  ec86419_2359_1_46 ec86419_2359_1_807

@[reducible] noncomputable def ec86419_2359_1_845 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319)) ec86419_2359_1_805

@[reducible] noncomputable def ec86419_2359_1_846 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec86419_2359_1_810

@[reducible] noncomputable def ec86419_2359_1_847 :
    Nat :=
  Nat.mul (nat_lit 230) ec86419_2359_1_835

theorem ec86419_2359_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_260 (ec86419_2359_1_766 P)

theorem ec86419_2359_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P) ec86419_2359_1_145 (ec86419_2359_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_296 (ec86419_2359_1_766 P)

@[reducible] noncomputable def ec86419_2359_1_853 :
    Nat :=
  Nat.mul (nat_lit 220) ec86419_2359_1_840

@[reducible] noncomputable def ec86419_2359_1_854 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_510

theorem ec86419_2359_1_855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_277 (ec86419_2359_1_766 P)

theorem ec86419_2359_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_285 (ec86419_2359_1_766 P)

@[reducible] noncomputable def ec86419_2359_1_858 :
    Nat :=
  Nat.add ec86419_2359_1_533 ec86419_2359_1_671

@[reducible] noncomputable def ec86419_2359_1_859 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_510

theorem ec86419_2359_1_860 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793

theorem ec86419_2359_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_263 (ec86419_2359_1_774 P)

theorem ec86419_2359_1_863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_158 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_309 (ec86419_2359_1_774 P)

theorem ec86419_2359_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_851 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_851 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_851 P)

theorem ec86419_2359_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_851 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_851 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_851 P)

theorem ec86419_2359_1_868 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793 ec86419_2359_1_96 ec86419_2359_1_793 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793

@[reducible] noncomputable def ec86419_2359_1_870 :
    Nat :=
  ec86419_2359_1_41 ec86419_2359_1_830

theorem ec86419_2359_1_871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P) ec86419_2359_1_158 (ec86419_2359_1_774 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_233 (ec86419_2359_1_774 P)

theorem ec86419_2359_1_872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_158 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_254 (ec86419_2359_1_774 P)

theorem ec86419_2359_1_873 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793

theorem ec86419_2359_1_874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_866 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_866 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_866 P)

theorem ec86419_2359_1_875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_66 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P)

@[reducible] noncomputable def ec86419_2359_1_876 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_531

theorem ec86419_2359_1_877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_866 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_866 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_866 P)

theorem ec86419_2359_1_879 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_867 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_867 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_867

@[reducible] noncomputable def ec86419_2359_1_880 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_531

theorem ec86419_2359_1_881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P) ec86419_2359_1_66 (ec86419_2359_1_800 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P)

theorem ec86419_2359_1_882 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_867 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_867 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_867

theorem ec86419_2359_1_885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_66 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P)

theorem ec86419_2359_1_887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600580) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600580) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_73 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P)

theorem ec86419_2359_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600580) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600580) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_73 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P)

theorem ec86419_2359_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5383294996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5383294996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5383294996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_98 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P)

@[reducible] noncomputable def ec86419_2359_1_891 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6374)) ec86419_2359_1_858

theorem ec86419_2359_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P) ec86419_2359_1_98 (ec86419_2359_1_811 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P)

theorem ec86419_2359_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5383294996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5383294996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5383294996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_98 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P)

theorem ec86419_2359_1_895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P) ec86419_2359_1_73 (ec86419_2359_1_809 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P)

theorem ec86419_2359_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566020) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_90 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P)

theorem ec86419_2359_1_898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566020) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_90 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P)

theorem ec86419_2359_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P) ec86419_2359_1_90 (ec86419_2359_1_813 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P)

@[reducible] noncomputable def ec86419_2359_1_901 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_552

@[reducible] noncomputable def ec86419_2359_1_902 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_552

theorem ec86419_2359_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_889 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_889 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_889 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_889 P)

@[reducible] noncomputable def ec86419_2359_1_904 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_2359_1_880

theorem ec86419_2359_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_896 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_896 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_896 P)

@[reducible] noncomputable def ec86419_2359_1_906 :
    Nat :=
  Nat.add ec86419_2359_1_722 ec86419_2359_1_523

theorem ec86419_2359_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_896 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_896 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_896 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_896 P)

theorem ec86419_2359_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_893 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_893 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_893 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_893 P)

theorem ec86419_2359_1_911 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837

theorem ec86419_2359_1_916 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837 ec86419_2359_1_82 ec86419_2359_1_837 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837

theorem ec86419_2359_1_918 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837

@[reducible] noncomputable def ec86419_2359_1_919 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_580

@[reducible] noncomputable def ec86419_2359_1_920 :
    Nat :=
  Nat.add ec86419_2359_1_671 ec86419_2359_1_614

@[reducible] noncomputable def ec86419_2359_1_922 :
    Nat :=
  Nat.add ec86419_2359_1_775 ec86419_2359_1_474

@[reducible] noncomputable def ec86419_2359_1_923 :
    Nat :=
  Nat.add ec86419_2359_1_676 ec86419_2359_1_581

@[reducible] noncomputable def ec86419_2359_1_927 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_580

@[reducible] noncomputable def ec86419_2359_1_933 :
    Nat :=
  ec86419_2359_1_6 ec86419_2359_1_906

@[reducible] noncomputable def ec86419_2359_1_934 :
    Nat :=
  Nat.add ec86419_2359_1_724 ec86419_2359_1_586

@[reducible] noncomputable def ec86419_2359_1_935 :
    Nat :=
  Nat.add ec86419_2359_1_759 ec86419_2359_1_521

@[reducible] noncomputable def ec86419_2359_1_936 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_2359_1_919

@[reducible] noncomputable def ec86419_2359_1_939 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_2359_1_927

@[reducible] noncomputable def ec86419_2359_1_940 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_615

@[reducible] noncomputable def ec86419_2359_1_941 :
    Nat :=
  ec86419_2359_1_41 ec86419_2359_1_923

@[reducible] noncomputable def ec86419_2359_1_942 :
    Nat :=
  ec86419_2359_1_41 ec86419_2359_1_920

@[reducible] noncomputable def ec86419_2359_1_943 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec86419_2359_1_922

theorem ec86419_2359_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_634 P) ec86419_2359_1_412 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_634 P) ec86419_2359_1_538 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_634 P) (Nat.add ec86419_2359_1_412 ec86419_2359_1_538) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_634 P) ec86419_2359_1_412 ec86419_2359_1_538

@[reducible] noncomputable def ec86419_2359_1_948 :
    Nat :=
  ec86419_2359_1_705 ec86419_2359_1_659

@[reducible] noncomputable def ec86419_2359_1_953 :
    Nat :=
  ec86419_2359_1_703 ec86419_2359_1_659

@[reducible] noncomputable def ec86419_2359_1_954 :
    Nat :=
  Nat.add ec86419_2359_1_658 ec86419_2359_1_709

theorem ec86419_2359_1_958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_295 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861

@[reducible] noncomputable def ec86419_2359_1_959 :
    Nat :=
  Nat.add ec86419_2359_1_545 ec86419_2359_1_781

theorem ec86419_2359_1_962 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 ec86419_2359_1_295 ec86419_2359_1_861 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861

theorem ec86419_2359_1_964 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861

theorem ec86419_2359_1_965 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_295 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861

theorem ec86419_2359_1_966 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_957 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_957 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_957 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_957

theorem ec86419_2359_1_968 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_957

theorem ec86419_2359_1_971 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_957 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_957 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_957

theorem ec86419_2359_1_972 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_957

theorem ec86419_2359_1_973 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_957 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_957

theorem ec86419_2359_1_974 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_146 d) :=
  ec86419_2359_1_242 ec86419_2359_1_913

theorem ec86419_2359_1_975 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913 ec86419_2359_1_146 ec86419_2359_1_913 :=
  ec86419_2359_1_305 ec86419_2359_1_913

theorem ec86419_2359_1_976 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914

theorem ec86419_2359_1_977 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914

theorem ec86419_2359_1_979 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 ec86419_2359_1_147 ec86419_2359_1_914 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914

theorem ec86419_2359_1_980 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912

theorem ec86419_2359_1_981 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913 d t :=
  ec86419_2359_1_303 ec86419_2359_1_913

theorem ec86419_2359_1_985 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912

theorem ec86419_2359_1_987 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912

theorem ec86419_2359_1_988 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_146 d) :=
  ec86419_2359_1_243 ec86419_2359_1_913

theorem ec86419_2359_1_990 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914

theorem ec86419_2359_1_991 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 ec86419_2359_1_156 ec86419_2359_1_912 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912

theorem ec86419_2359_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_260 (ec86419_2359_1_928 P)

theorem ec86419_2359_1_995 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_984 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_984

theorem ec86419_2359_1_996 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_989 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_989 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_989

theorem ec86419_2359_1_997 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_989 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_989

theorem ec86419_2359_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_285 (ec86419_2359_1_928 P)

theorem ec86419_2359_1_999 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_989

theorem ec86419_2359_1_1000 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_983 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_983

theorem ec86419_2359_1_1001 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_983 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_983

theorem ec86419_2359_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_277 (ec86419_2359_1_928 P)

theorem ec86419_2359_1_1004 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_984

theorem ec86419_2359_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P) ec86419_2359_1_145 (ec86419_2359_1_928 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_296 (ec86419_2359_1_928 P)

theorem ec86419_2359_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_152 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P)

theorem ec86419_2359_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) ec86419_2359_1_137 (ec86419_2359_1_930 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P)

theorem ec86419_2359_1_1009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P)

theorem ec86419_2359_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) ec86419_2359_1_172 (ec86419_2359_1_932 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P)

theorem ec86419_2359_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_172 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P)

theorem ec86419_2359_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) ec86419_2359_1_152 (ec86419_2359_1_931 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P)

theorem ec86419_2359_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P)

theorem ec86419_2359_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1003 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1003 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1003 P)

theorem ec86419_2359_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3323024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3323024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P)

theorem ec86419_2359_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3323024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3323024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_137 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P)

theorem ec86419_2359_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_172 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P)

theorem ec86419_2359_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3323024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3323024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_137 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P)

theorem ec86419_2359_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1003 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1003 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1003 P)

theorem ec86419_2359_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_152 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P)

theorem ec86419_2359_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1017 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1017 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1017 P)

theorem ec86419_2359_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1014 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1014 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1014 P)

theorem ec86419_2359_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1017 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1017 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1017 P)

theorem ec86419_2359_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1008 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1008 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1008 P)

theorem ec86419_2359_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1017 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1017 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1017 P)

theorem ec86419_2359_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1014 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1014 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1014 P)

theorem ec86419_2359_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1014 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1014 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1014 P)

theorem ec86419_2359_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1008 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1008 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1008 P)

theorem ec86419_2359_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1008 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1008 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1008 P)

theorem ec86419_2359_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P) ec86419_2359_1_8 (ec86419_2359_1_310 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P) ec86419_2359_1_8 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_2359_1_310 P) (ec86419_2359_1_631 P)

theorem ec86419_2359_1_1041 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956 d t :=
  ec86419_2359_1_263 ec86419_2359_1_956

theorem ec86419_2359_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_77 ec86419_2359_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_624 P ec86419_2359_1_8 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_2359_1_310 P) (ec86419_2359_1_631 P)

theorem ec86419_2359_1_1046 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_158 d) :=
  ec86419_2359_1_309 ec86419_2359_1_956

theorem ec86419_2359_1_1047 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_158 d) :=
  ec86419_2359_1_254 ec86419_2359_1_956

theorem ec86419_2359_1_1049 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956 ec86419_2359_1_158 ec86419_2359_1_956 :=
  ec86419_2359_1_233 ec86419_2359_1_956

theorem ec86419_2359_1_1050 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_1042 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_1042 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_1042

theorem ec86419_2359_1_1051 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_1042 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_1042 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_1042

@[reducible] noncomputable def ec86419_2359_1_1053 :
    Nat :=
  Nat.add ec86419_2359_1_572 ec86419_2359_1_870

theorem ec86419_2359_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_158 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_309 (ec86419_2359_1_992 P)

theorem ec86419_2359_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P) ec86419_2359_1_158 (ec86419_2359_1_992 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_233 (ec86419_2359_1_992 P)

theorem ec86419_2359_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_263 (ec86419_2359_1_992 P)

theorem ec86419_2359_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_158 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_254 (ec86419_2359_1_992 P)

theorem ec86419_2359_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1060 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1060 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1060 P)

theorem ec86419_2359_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1060 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1060 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1060 P)

@[reducible] noncomputable def ec86419_2359_1_1067 :
    Nat :=
  Nat.add ec86419_2359_1_741 ec86419_2359_1_770

@[reducible] noncomputable def ec86419_2359_1_1068 :
    Nat :=
  Nat.add ec86419_2359_1_747 ec86419_2359_1_773

@[reducible] noncomputable def ec86419_2359_1_1075 :
    Nat :=
  ec86419_2359_1_39 ec86419_2359_1_1068

@[reducible] noncomputable def ec86419_2359_1_1078 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6118)) ec86419_2359_1_1067

theorem ec86419_2359_1_1082 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_114) ec86419_2359_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec86419_2359_1_957 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_2359_1_114)) (Nat.mul n ec86419_2359_1_409) :=
  ec86419_2359_1_972 ec86419_2359_1_114 ec86419_2359_1_409

theorem ec86419_2359_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_132 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)

theorem ec86419_2359_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50753437952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50753437952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_165 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)

theorem ec86419_2359_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50753437952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50753437952) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)

theorem ec86419_2359_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50753437952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50753437952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_165 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)

theorem ec86419_2359_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) ec86419_2359_1_132 (ec86419_2359_1_1052 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)

theorem ec86419_2359_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)

theorem ec86419_2359_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) ec86419_2359_1_165 (ec86419_2359_1_1055 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)

theorem ec86419_2359_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_132 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)

theorem ec86419_2359_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1086 P)

theorem ec86419_2359_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1092 P)

theorem ec86419_2359_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1086 P)

theorem ec86419_2359_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) ec86419_2359_1_171 (ec86419_2359_1_1063 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P)

theorem ec86419_2359_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_157 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P)

theorem ec86419_2359_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_171 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P)

theorem ec86419_2359_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1092 P)

theorem ec86419_2359_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P)

theorem ec86419_2359_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1086 P)

theorem ec86419_2359_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_157 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P)

theorem ec86419_2359_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_171 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P)

theorem ec86419_2359_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1086 P)

theorem ec86419_2359_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P)

theorem ec86419_2359_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1092 P)

theorem ec86419_2359_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) ec86419_2359_1_157 (ec86419_2359_1_1062 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P)

theorem ec86419_2359_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1092 P)

@[reducible] noncomputable def ec86419_2359_1_1115 :
    Nat :=
  Nat.add ec86419_2359_1_787 ec86419_2359_1_804

@[reducible] noncomputable def ec86419_2359_1_1117 :
    Nat :=
  Nat.add ec86419_2359_1_757 ec86419_2359_1_876

theorem ec86419_2359_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) ec86419_2359_1_229 (ec86419_2359_1_1070 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)

theorem ec86419_2359_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) ec86419_2359_1_141 (ec86419_2359_1_1077 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P)

theorem ec86419_2359_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10564680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10564680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_229 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)

theorem ec86419_2359_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 774692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 774692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P)

theorem ec86419_2359_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 774692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 774692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P)

theorem ec86419_2359_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 774692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 774692) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P)

theorem ec86419_2359_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10564680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10564680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_229 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)

@[reducible] noncomputable def ec86419_2359_1_1129 :
    Nat :=
  Nat.add ec86419_2359_1_772 ec86419_2359_1_853

theorem ec86419_2359_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10564680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10564680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)

theorem ec86419_2359_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1127 P)

theorem ec86419_2359_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1127 P)

theorem ec86419_2359_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 345956943104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 345956943104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)

@[reducible] noncomputable def ec86419_2359_1_1135 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1115

theorem ec86419_2359_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 345956943104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 345956943104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)

theorem ec86419_2359_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1127 P)

theorem ec86419_2359_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1127 P)

theorem ec86419_2359_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) ec86419_2359_1_160 (ec86419_2359_1_1080 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)

theorem ec86419_2359_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1127 P)

theorem ec86419_2359_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 345956943104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 345956943104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)

theorem ec86419_2359_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1124 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1124 P)

theorem ec86419_2359_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1124 P)

theorem ec86419_2359_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1136 P)

@[reducible] noncomputable def ec86419_2359_1_1147 :
    Nat :=
  Nat.add ec86419_2359_1_808 ec86419_2359_1_840

@[reducible] noncomputable def ec86419_2359_1_1148 :
    Nat :=
  Nat.add ec86419_2359_1_859 ec86419_2359_1_784

theorem ec86419_2359_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1136 P)

theorem ec86419_2359_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1136 P)

theorem ec86419_2359_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1136 P)

@[reducible] noncomputable def ec86419_2359_1_1152 :
    Nat :=
  ec86419_2359_1_39 ec86419_2359_1_1129

@[reducible] noncomputable def ec86419_2359_1_1155 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191999)) ec86419_2359_1_1117

@[reducible] noncomputable def ec86419_2359_1_1157 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1148

@[reducible] noncomputable def ec86419_2359_1_1158 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1147

@[reducible] noncomputable def ec86419_2359_1_1159 :
    Nat :=
  Nat.add ec86419_2359_1_760 ec86419_2359_1_933

@[reducible] noncomputable def ec86419_2359_1_1165 :
    Nat :=
  Nat.add ec86419_2359_1_768 ec86419_2359_1_939

@[reducible] noncomputable def ec86419_2359_1_1167 :
    Nat :=
  Nat.add ec86419_2359_1_779 ec86419_2359_1_943

@[reducible] noncomputable def ec86419_2359_1_1169 :
    Nat :=
  ec86419_2359_1_47 ec86419_2359_1_1165

theorem ec86419_2359_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) ec86419_2359_1_114 ec86419_2359_1_251 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1086 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_2359_1_114) (Nat.mul n ec86419_2359_1_251) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1094 P ec86419_2359_1_114 ec86419_2359_1_251

theorem ec86419_2359_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) ec86419_2359_1_114 ec86419_2359_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1092 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_2359_1_114) (Nat.mul n ec86419_2359_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1095 P ec86419_2359_1_114 ec86419_2359_1_306

@[reducible] noncomputable def ec86419_2359_1_1175 :
    Nat :=
  Nat.add ec86419_2359_1_904 ec86419_2359_1_902

theorem ec86419_2359_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)) (ec86419_2359_1_94 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_77 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_624 P (nat_lit 1) (ec86419_2359_1_94 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec86419_2359_1_1040 P)

theorem ec86419_2359_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) ec86419_2359_1_114 ec86419_2359_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_2359_1_114) (Nat.mul n ec86419_2359_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1149 P ec86419_2359_1_114 ec86419_2359_1_265

theorem ec86419_2359_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7910760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7910760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_253 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)

theorem ec86419_2359_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7910760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7910760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)

theorem ec86419_2359_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7910760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7910760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_253 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)

theorem ec86419_2359_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) ec86419_2359_1_114 ec86419_2359_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1127 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_2359_1_114) (Nat.mul n ec86419_2359_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1139 P ec86419_2359_1_114 ec86419_2359_1_387

@[reducible] noncomputable def ec86419_2359_1_1184 :
    Nat :=
  Nat.add ec86419_2359_1_847 ec86419_2359_1_953

theorem ec86419_2359_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) ec86419_2359_1_253 (ec86419_2359_1_1162 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)

theorem ec86419_2359_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1178 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1178 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1178 P)

theorem ec86419_2359_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1178 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1178 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1178 P)

theorem ec86419_2359_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1178 P)

theorem ec86419_2359_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1178 P)

theorem ec86419_2359_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1178 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1178 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1178 P)

@[reducible] noncomputable def ec86419_2359_1_1192 :
    Nat :=
  Nat.add ec86419_2359_1_936 ec86419_2359_1_901

@[reducible] noncomputable def ec86419_2359_1_1193 :
    Nat :=
  Nat.add ec86419_2359_1_891 ec86419_2359_1_941

@[reducible] noncomputable def ec86419_2359_1_1197 :
    Nat :=
  ec86419_2359_1_39 ec86419_2359_1_1184

@[reducible] noncomputable def ec86419_2359_1_1204 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1192

@[reducible] noncomputable def ec86419_2359_1_1205 :
    Nat :=
  Nat.add ec86419_2359_1_795 ec86419_2359_1_1053

@[reducible] noncomputable def ec86419_2359_1_1209 :
    Nat :=
  Nat.add ec86419_2359_1_758 ec86419_2359_1_1078

@[reducible] noncomputable def ec86419_2359_1_1210 :
    Nat :=
  Nat.add ec86419_2359_1_948 ec86419_2359_1_940

@[reducible] noncomputable def ec86419_2359_1_1217 :
    Nat :=
  ec86419_2359_1_39 ec86419_2359_1_1210

theorem ec86419_2359_1_1218 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 ec86419_2359_1_101 ec86419_2359_1_567 :=
  ec86419_2359_1_821 ec86419_2359_1_101 ec86419_2359_1_52 ec86419_2359_1_567 ec86419_2359_1_817

theorem ec86419_2359_1_1219 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735 ec86419_2359_1_81 ec86419_2359_1_566 :=
  ec86419_2359_1_826 ec86419_2359_1_81 ec86419_2359_1_53 ec86419_2359_1_566 ec86419_2359_1_824

theorem ec86419_2359_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P) ec86419_2359_1_88 (ec86419_2359_1_618 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_856 P ec86419_2359_1_88 (ec86419_2359_1_59 P) (ec86419_2359_1_618 P) (ec86419_2359_1_852 P)

theorem ec86419_2359_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P) ec86419_2359_1_65 (ec86419_2359_1_578 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_862 P ec86419_2359_1_65 (ec86419_2359_1_167 P) (ec86419_2359_1_578 P) (ec86419_2359_1_871 P)

theorem ec86419_2359_1_1229 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793 ec86419_2359_1_49 ec86419_2359_1_370 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793 ec86419_2359_1_49 ec86419_2359_1_577 ec86419_2359_1_370 ec86419_2359_1_868

theorem ec86419_2359_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P) ec86419_2359_1_27 (ec86419_2359_1_314 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P) ec86419_2359_1_27 (ec86419_2359_1_609 P) (ec86419_2359_1_314 P) (ec86419_2359_1_881 P)

theorem ec86419_2359_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P) ec86419_2359_1_2 ec86419_2359_1_407 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P) ec86419_2359_1_2 (ec86419_2359_1_606 P) ec86419_2359_1_407 (ec86419_2359_1_899 P)

theorem ec86419_2359_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P) ec86419_2359_1_30 ec86419_2359_1_413 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P) ec86419_2359_1_30 (ec86419_2359_1_599 P) ec86419_2359_1_413 (ec86419_2359_1_895 P)

theorem ec86419_2359_1_1235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P) ec86419_2359_1_11 ec86419_2359_1_410 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P) ec86419_2359_1_11 (ec86419_2359_1_609 P) ec86419_2359_1_410 (ec86419_2359_1_892 P)

theorem ec86419_2359_1_1239 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837 ec86419_2359_1_37 ec86419_2359_1_339 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837 ec86419_2359_1_37 ec86419_2359_1_656 ec86419_2359_1_339 ec86419_2359_1_916

@[reducible] noncomputable def ec86419_2359_1_1244 :
    Nat :=
  Nat.add ec86419_2359_1_1175 ec86419_2359_1_854

@[reducible] noncomputable def ec86419_2359_1_1245 :
    Nat :=
  ec86419_2359_1_15 ec86419_2359_1_1244

@[reducible] noncomputable def ec86419_2359_1_1248 :
    Nat :=
  Nat.add ec86419_2359_1_942 ec86419_2359_1_1193

theorem ec86419_2359_1_1249 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 ec86419_2359_1_131 ec86419_2359_1_736 :=
  ec86419_2359_1_964 ec86419_2359_1_131 ec86419_2359_1_54 ec86419_2359_1_736 ec86419_2359_1_962

theorem ec86419_2359_1_1255 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 ec86419_2359_1_93 ec86419_2359_1_785 :=
  ec86419_2359_1_985 ec86419_2359_1_93 ec86419_2359_1_53 ec86419_2359_1_785 ec86419_2359_1_991

theorem ec86419_2359_1_1256 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913 ec86419_2359_1_81 ec86419_2359_1_797 :=
  ec86419_2359_1_981 ec86419_2359_1_81 ec86419_2359_1_53 ec86419_2359_1_797 ec86419_2359_1_975

theorem ec86419_2359_1_1257 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 ec86419_2359_1_80 ec86419_2359_1_792 :=
  ec86419_2359_1_990 ec86419_2359_1_80 ec86419_2359_1_52 ec86419_2359_1_792 ec86419_2359_1_979

theorem ec86419_2359_1_1258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P) ec86419_2359_1_88 (ec86419_2359_1_803 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_998 P ec86419_2359_1_88 (ec86419_2359_1_59 P) (ec86419_2359_1_803 P) (ec86419_2359_1_1005 P)

@[reducible] noncomputable def ec86419_2359_1_1259 :
    Nat :=
  Nat.add ec86419_2359_1_1135 ec86419_2359_1_1158

theorem ec86419_2359_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) ec86419_2359_1_78 (ec86419_2359_1_801 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1015 P ec86419_2359_1_78 (ec86419_2359_1_86 P) (ec86419_2359_1_801 P) (ec86419_2359_1_1013 P)

theorem ec86419_2359_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) ec86419_2359_1_70 (ec86419_2359_1_587 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1019 P ec86419_2359_1_70 (ec86419_2359_1_595 P) (ec86419_2359_1_587 P) (ec86419_2359_1_1007 P)

theorem ec86419_2359_1_1262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) ec86419_2359_1_75 (ec86419_2359_1_588 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1009 P ec86419_2359_1_75 (ec86419_2359_1_591 P) (ec86419_2359_1_588 P) (ec86419_2359_1_1010 P)

theorem ec86419_2359_1_1263 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 ec86419_2359_1_31 ec86419_2359_1_322 :=
  ec86419_2359_1_821 ec86419_2359_1_31 ec86419_2359_1_54 ec86419_2359_1_322 ec86419_2359_1_1218

theorem ec86419_2359_1_1264 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_735 ec86419_2359_1_45 ec86419_2359_1_344 :=
  ec86419_2359_1_826 ec86419_2359_1_45 ec86419_2359_1_60 ec86419_2359_1_344 ec86419_2359_1_1219

@[reducible] noncomputable def ec86419_2359_1_1266 :
    Nat :=
  Nat.add ec86419_2359_1_1075 ec86419_2359_1_1197

theorem ec86419_2359_1_1272 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956 ec86419_2359_1_65 ec86419_2359_1_565 :=
  ec86419_2359_1_1041 ec86419_2359_1_65 ec86419_2359_1_692 ec86419_2359_1_565 ec86419_2359_1_1049

theorem ec86419_2359_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_766 P) ec86419_2359_1_32 ec86419_2359_1_332 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_856 P ec86419_2359_1_32 (ec86419_2359_1_135 P) ec86419_2359_1_332 (ec86419_2359_1_1225 P)

theorem ec86419_2359_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_774 P) ec86419_2359_1_34 ec86419_2359_1_395 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_862 P ec86419_2359_1_34 (ec86419_2359_1_86 P) ec86419_2359_1_395 (ec86419_2359_1_1227 P)

@[reducible] noncomputable def ec86419_2359_1_1277 :
    Nat :=
  Nat.add ec86419_2359_1_1155 ec86419_2359_1_1204

theorem ec86419_2359_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P) ec86419_2359_1_65 ec86419_2359_1_850 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1059 P ec86419_2359_1_65 (ec86419_2359_1_167 P) ec86419_2359_1_850 (ec86419_2359_1_1058 P)

theorem ec86419_2359_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_468 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)

theorem ec86419_2359_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_468 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)

theorem ec86419_2359_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) ec86419_2359_1_468 (ec86419_2359_1_1268 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)

theorem ec86419_2359_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)

theorem ec86419_2359_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1283 P)

theorem ec86419_2359_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1283 P)

theorem ec86419_2359_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1283 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1283 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1283 P)

theorem ec86419_2359_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1283 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1283 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1283 P)

theorem ec86419_2359_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1283 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1283 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1283 P)

@[reducible] noncomputable def ec86419_2359_1_1293 :
    Nat :=
  Nat.add ec86419_2359_1_1169 ec86419_2359_1_1209

theorem ec86419_2359_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_634 P) (Nat.add ec86419_2359_1_173 ec86419_2359_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_634 P) (ec86419_2359_1_94 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec86419_2359_1_173 ec86419_2359_1_301 (ec86419_2359_1_635 P (nat_lit 1) (ec86419_2359_1_94 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec86419_2359_1_1040 P)) (ec86419_2359_1_635 P ec86419_2359_1_8 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_2359_1_310 P) (ec86419_2359_1_631 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

theorem ec86419_2359_1_1300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) ec86419_2359_1_83 (ec86419_2359_1_780 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1085 P ec86419_2359_1_83 (ec86419_2359_1_595 P) (ec86419_2359_1_780 P) (ec86419_2359_1_1090 P)

theorem ec86419_2359_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) ec86419_2359_1_61 (ec86419_2359_1_782 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1089 P ec86419_2359_1_61 (ec86419_2359_1_591 P) (ec86419_2359_1_782 P) (ec86419_2359_1_1088 P)

theorem ec86419_2359_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)

theorem ec86419_2359_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)

theorem ec86419_2359_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_493 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)

theorem ec86419_2359_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_493 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)

theorem ec86419_2359_1_1308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_1305 P v)

theorem ec86419_2359_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1305 P v)

theorem ec86419_2359_1_1310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1305 P v)

theorem ec86419_2359_1_1311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1305 P v)

theorem ec86419_2359_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1305 P v) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1305 P v)

theorem ec86419_2359_1_1313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1305 P v)

theorem ec86419_2359_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) ec86419_2359_1_87 (ec86419_2359_1_783 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1108 P ec86419_2359_1_87 (ec86419_2359_1_606 P) (ec86419_2359_1_783 P) (ec86419_2359_1_1110 P)

theorem ec86419_2359_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) ec86419_2359_1_69 (ec86419_2359_1_814 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1102 P ec86419_2359_1_69 (ec86419_2359_1_570 P) (ec86419_2359_1_814 P) (ec86419_2359_1_1097 P)

theorem ec86419_2359_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) ec86419_2359_1_168 (ec86419_2359_1_761 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1130 P ec86419_2359_1_168 (ec86419_2359_1_640 P) (ec86419_2359_1_761 P) (ec86419_2359_1_1118 P)

theorem ec86419_2359_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) ec86419_2359_1_62 (ec86419_2359_1_827 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1126 P ec86419_2359_1_62 (ec86419_2359_1_595 P) (ec86419_2359_1_827 P) (ec86419_2359_1_1120 P)

@[reducible] noncomputable def ec86419_2359_1_1320 :
    Nat :=
  Nat.add ec86419_2359_1_1157 ec86419_2359_1_1245

theorem ec86419_2359_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) ec86419_2359_1_63 (ec86419_2359_1_815 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1134 P ec86419_2359_1_63 (ec86419_2359_1_640 P) (ec86419_2359_1_815 P) (ec86419_2359_1_1141 P)

theorem ec86419_2359_1_1322 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 ec86419_2359_1_68 ec86419_2359_1_573 :=
  ec86419_2359_1_964 ec86419_2359_1_68 ec86419_2359_1_53 ec86419_2359_1_573 ec86419_2359_1_1249

theorem ec86419_2359_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) ec86419_2359_1_35 ec86419_2359_1_405 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1019 P ec86419_2359_1_35 (ec86419_2359_1_86 P) ec86419_2359_1_405 (ec86419_2359_1_1261 P)

theorem ec86419_2359_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) ec86419_2359_1_43 ec86419_2359_1_383 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1009 P ec86419_2359_1_43 (ec86419_2359_1_86 P) ec86419_2359_1_383 (ec86419_2359_1_1262 P)

theorem ec86419_2359_1_1330 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 ec86419_2359_1_42 ec86419_2359_1_381 :=
  ec86419_2359_1_985 ec86419_2359_1_42 ec86419_2359_1_577 ec86419_2359_1_381 ec86419_2359_1_1255

theorem ec86419_2359_1_1331 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 ec86419_2359_1_25 ec86419_2359_1_341 :=
  ec86419_2359_1_990 ec86419_2359_1_25 ec86419_2359_1_577 ec86419_2359_1_341 ec86419_2359_1_1257

theorem ec86419_2359_1_1332 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec86419_2359_1_146 ec86419_2359_1_913 ec86419_2359_1_45 ec86419_2359_1_344 :=
  ec86419_2359_1_981 ec86419_2359_1_45 ec86419_2359_1_577 ec86419_2359_1_344 ec86419_2359_1_1256

theorem ec86419_2359_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec86419_2359_1_145 (ec86419_2359_1_928 P) ec86419_2359_1_32 ec86419_2359_1_332 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_998 P ec86419_2359_1_32 (ec86419_2359_1_596 P) ec86419_2359_1_332 (ec86419_2359_1_1258 P)

theorem ec86419_2359_1_1334 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 ec86419_2359_1_956 ec86419_2359_1_34 ec86419_2359_1_395 :=
  ec86419_2359_1_1041 ec86419_2359_1_34 ec86419_2359_1_58 ec86419_2359_1_395 ec86419_2359_1_1272

theorem ec86419_2359_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) ec86419_2359_1_50 ec86419_2359_1_388 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1015 P ec86419_2359_1_50 (ec86419_2359_1_596 P) ec86419_2359_1_388 (ec86419_2359_1_1260 P)

theorem ec86419_2359_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) ec86419_2359_1_169 (ec86419_2359_1_967 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1180 P ec86419_2359_1_169 ec86419_2359_1_577 (ec86419_2359_1_967 P) (ec86419_2359_1_1185 P)

@[reducible] noncomputable def ec86419_2359_1_1340 :
    Nat :=
  Nat.add ec86419_2359_1_1217 ec86419_2359_1_1266

theorem ec86419_2359_1_1342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec86419_2359_1_158 (ec86419_2359_1_992 P) ec86419_2359_1_34 ec86419_2359_1_395 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1059 P ec86419_2359_1_34 ec86419_2359_1_692 ec86419_2359_1_395 (ec86419_2359_1_1279 P)

theorem ec86419_2359_1_1343 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 ec86419_2359_1_28 ec86419_2359_1_358 :=
  ec86419_2359_1_964 ec86419_2359_1_28 ec86419_2359_1_58 ec86419_2359_1_358 ec86419_2359_1_1322

@[reducible] noncomputable def ec86419_2359_1_1344 :
    Nat :=
  Nat.add ec86419_2359_1_1152 ec86419_2359_1_1320

theorem ec86419_2359_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) ec86419_2359_1_23 ec86419_2359_1_352 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1089 P ec86419_2359_1_23 (ec86419_2359_1_570 P) ec86419_2359_1_352 (ec86419_2359_1_1302 P)

theorem ec86419_2359_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) ec86419_2359_1_48 ec86419_2359_1_397 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1085 P ec86419_2359_1_48 (ec86419_2359_1_568 P) ec86419_2359_1_397 (ec86419_2359_1_1300 P)

theorem ec86419_2359_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) ec86419_2359_1_21 ec86419_2359_1_404 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1108 P ec86419_2359_1_21 (ec86419_2359_1_568 P) ec86419_2359_1_404 (ec86419_2359_1_1314 P)

theorem ec86419_2359_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) ec86419_2359_1_14 ec86419_2359_1_319 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1102 P ec86419_2359_1_14 (ec86419_2359_1_599 P) ec86419_2359_1_319 (ec86419_2359_1_1315 P)

theorem ec86419_2359_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) ec86419_2359_1_91 (ec86419_2359_1_621 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1130 P ec86419_2359_1_91 ec86419_2359_1_60 (ec86419_2359_1_621 P) (ec86419_2359_1_1318 P)

theorem ec86419_2359_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) ec86419_2359_1_33 ec86419_2359_1_340 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1126 P ec86419_2359_1_33 (ec86419_2359_1_669 P) ec86419_2359_1_340 (ec86419_2359_1_1319 P)

theorem ec86419_2359_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) ec86419_2359_1_1 ec86419_2359_1_379 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1134 P ec86419_2359_1_1 (ec86419_2359_1_609 P) ec86419_2359_1_379 (ec86419_2359_1_1321 P)

@[reducible] noncomputable def ec86419_2359_1_1357 :
    Nat :=
  Nat.add ec86419_2359_1_1277 ec86419_2359_1_1259

theorem ec86419_2359_1_1359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_295 (nat_lit 1)) :=
  ec86419_2359_1_958 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec86419_2359_1_1343

theorem ec86419_2359_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_679 (ec86419_2359_1_1360 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)

theorem ec86419_2359_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_132 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1091 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec86419_2359_1_1348 P)

theorem ec86419_2359_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_679 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)

theorem ec86419_2359_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_679 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)

theorem ec86419_2359_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)

theorem ec86419_2359_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_165 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1087 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50753437952)) (ec86419_2359_1_1349 P)

theorem ec86419_2359_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1368 P)

theorem ec86419_2359_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) ec86419_2359_1_72 ec86419_2359_1_633 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1180 P ec86419_2359_1_72 (ec86419_2359_1_669 P) ec86419_2359_1_633 (ec86419_2359_1_1339 P)

theorem ec86419_2359_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) ec86419_2359_1_5 ec86419_2359_1_369 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1130 P ec86419_2359_1_5 (ec86419_2359_1_135 P) ec86419_2359_1_369 (ec86419_2359_1_1353 P)

theorem ec86419_2359_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_160 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1138 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 345956943104)) (ec86419_2359_1_1356 P)

theorem ec86419_2359_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) ec86419_2359_1_577 ec86419_2359_1_752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_2359_1_577) (Nat.mul n ec86419_2359_1_752) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1377 P ec86419_2359_1_577 ec86419_2359_1_752

@[reducible] noncomputable def ec86419_2359_1_1389 :
    Nat :=
  Nat.add ec86419_2359_1_1293 ec86419_2359_1_1340

@[reducible] noncomputable def ec86419_2359_1_1425 :
    Nat :=
  Nat.add ec86419_2359_1_1344 ec86419_2359_1_1357

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


