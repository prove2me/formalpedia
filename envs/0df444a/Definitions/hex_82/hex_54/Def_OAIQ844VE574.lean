-- Prove2me | Definitions.hex_82.hex_54.Def_OAIQ844VE574
-- name    : OAIQ844VE574
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:36:32.227632+00:00
-- url     : https://prove2.me/theorems/82549a33-0151-534e-ae4b-3690574562c1
-- title:
--   Definitions bundle OAIQ844VE574 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 467 declarations of OpenAI's Lean: 161 definitions and 306 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2642_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec86419_1889_1_231` and 121 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean), [`EffectiveVojta_Obstruction_TransportPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportPath.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE563`, `OAIQ844VE566` and `OAIQ844VE567` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE578`.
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
import Definitions.hex_8a.hex_60.Def_OAIQ844VE566
import Definitions.hex_2f.hex_fe.Def_OAIQ844VE567

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

theorem ec82752_1634_1_2044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_774 P) (ec82752_1634_1_1899 P t i) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_774 P) (ec82752_1634_1_1899 P t i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) (Nat.add ec82752_1634_1_1354 ec82752_1634_1_1435) (ec82752_1634_1_1403 P ec82752_1634_1_1354 ec82752_1634_1_1435 Bool.true Bool.true (ec82752_1634_1_1403 P ec82752_1634_1_1222 ec82752_1634_1_1292 Bool.true Bool.true (ec82752_1634_1_1403 P ec82752_1634_1_1163 ec82752_1634_1_583 Bool.false Bool.true (ec82752_1634_1_1410 P ec82752_1634_1_1151 Bool.false (nat_lit 99) (ec82752_1634_1_1721 P (ec82752_1634_1_119 (ec82752_1634_1_759 P) (ec82752_1634_1_764 P) (ec82752_1634_1_1224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) (Nat.add ec82752_1634_1_1441 ec82752_1634_1_1464) (ec82752_1634_1_759 P) (ec82752_1634_1_791 P) ec82752_1634_1_663 (Nat.mul (nat_lit 2) ec82752_1634_1_973) (ec82752_1634_1_2018 P t i) (ec82752_1634_1_2020 P t i (ec82752_1634_1_764 P) ec82752_1634_1_973 (nat_lit 2) (ec82752_1634_1_2012 P t i ec82752_1634_1_530 (ec82752_1634_1_764 P) (ec82752_1634_1_2021 P t i) (ec82752_1634_1_2037 P t i))) (nat_lit 49) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec82752_1634_1_2043 P t i ec82752_1634_1_1441 ec82752_1634_1_1464 Bool.true Bool.true (ec82752_1634_1_2043 P t i ec82752_1634_1_1287 ec82752_1634_1_1396 Bool.true Bool.false (ec82752_1634_1_2043 P t i ec82752_1634_1_716 ec82752_1634_1_1257 Bool.true Bool.true (ec82752_1634_1_2033 P t i ec82752_1634_1_678 Bool.true (nat_lit 581311980361694438657412300729) (ec82752_1634_1_2016 P t i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_2014 P t i)) (ec82752_1634_1_2032 P t i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec82752_1634_1_2043 P t i ec82752_1634_1_1053 ec82752_1634_1_1127 Bool.true Bool.false (ec82752_1634_1_2016 P t i ec82752_1634_1_477 ec82752_1634_1_189 ec82752_1634_1_719 ec82752_1634_1_672 (ec82752_1634_1_2020 P t i ec82752_1634_1_456 ec82752_1634_1_697 (nat_lit 100) (ec82752_1634_1_2012 P t i ec82752_1634_1_86 ec82752_1634_1_456 (ec82752_1634_1_950 P) (ec82752_1634_1_2026 P t i))) (ec82752_1634_1_2028 P t i (nat_lit 70) (ec82752_1634_1_2032 P t i)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec82752_1634_1_2033 P t i ec82752_1634_1_1110 Bool.false (nat_lit 31512985599) (ec82752_1634_1_2013 P t i (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_781 ec82752_1634_1_850 (ec82752_1634_1_2012 P t i ec82752_1634_1_308 (ec82752_1634_1_447 P) (ec82752_1634_1_1236 P) (ec82752_1634_1_2035 P t i)) (ec82752_1634_1_2025 P t i) (ec82752_1634_1_60 P))))) (ec82752_1634_1_2043 P t i ec82752_1634_1_1295 ec82752_1634_1_1285 Bool.false Bool.false (ec82752_1634_1_2043 P t i ec82752_1634_1_1180 ec82752_1634_1_1204 Bool.false Bool.false (ec82752_1634_1_2033 P t i ec82752_1634_1_1174 Bool.false (nat_lit 3276799) (ec82752_1634_1_2022 P t i (ec82752_1634_1_547 P) (ec82752_1634_1_617 P) ec82752_1634_1_906 ec82752_1634_1_893 (ec82752_1634_1_2012 P t i ec82752_1634_1_468 (ec82752_1634_1_547 P) (ec82752_1634_1_1353 P) (ec82752_1634_1_2040 P t i)) (ec82752_1634_1_2023 P t i ec82752_1634_1_425 (ec82752_1634_1_617 P) (ec82752_1634_1_1329 P) (ec82752_1634_1_2042 P t i)) (ec82752_1634_1_581 P))) (ec82752_1634_1_2033 P t i ec82752_1634_1_1196 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_1634_1_2014 P t i) (ec82752_1634_1_814 P) (ec82752_1634_1_764 P) ec82752_1634_1_951 ec82752_1634_1_975 (ec82752_1634_1_2012 P t i ec82752_1634_1_518 (ec82752_1634_1_814 P) (ec82752_1634_1_2019 P t i) (ec82752_1634_1_2041 P t i)) (ec82752_1634_1_2023 P t i ec82752_1634_1_530 (ec82752_1634_1_764 P) (ec82752_1634_1_2021 P t i) (ec82752_1634_1_2037 P t i)) (ec82752_1634_1_778 P)))) (ec82752_1634_1_2043 P t i ec82752_1634_1_1164 ec82752_1634_1_1175 Bool.false Bool.false (ec82752_1634_1_2033 P t i ec82752_1634_1_1150 Bool.false (nat_lit 99) (ec82752_1634_1_2022 P t i (ec82752_1634_1_759 P) (ec82752_1634_1_818 P) ec82752_1634_1_677 ec82752_1634_1_993 (ec82752_1634_1_2012 P t i ec82752_1634_1_6 (ec82752_1634_1_759 P) ec82752_1634_1_285 (ec82752_1634_1_2004 P t i)) (ec82752_1634_1_2023 P t i ec82752_1634_1_559 (ec82752_1634_1_818 P) (ec82752_1634_1_2039 P t i) (ec82752_1634_1_2031 P t i)) (ec82752_1634_1_776 P))) (ec82752_1634_1_2033 P t i ec82752_1634_1_1172 Bool.false (nat_lit 3276799) (ec82752_1634_1_2022 P t i (ec82752_1634_1_61 P) (ec82752_1634_1_547 P) ec82752_1634_1_874 ec82752_1634_1_902 (ec82752_1634_1_2020 P t i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_847 (nat_lit 10000) (ec82752_1634_1_2012 P t i ec82752_1634_1_388 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1297 P) (ec82752_1634_1_1993 P t i))) (ec82752_1634_1_2023 P t i ec82752_1634_1_468 (ec82752_1634_1_547 P) (ec82752_1634_1_1353 P) (ec82752_1634_1_2040 P t i)) (ec82752_1634_1_986 P)))))) (ec82752_1634_1_2043 P t i ec82752_1634_1_1394 ec82752_1634_1_1416 Bool.false Bool.true (ec82752_1634_1_2043 P t i ec82752_1634_1_1279 ec82752_1634_1_1293 Bool.false Bool.false (ec82752_1634_1_2043 P t i ec82752_1634_1_1156 ec82752_1634_1_1169 Bool.false Bool.false (ec82752_1634_1_2033 P t i ec82752_1634_1_1146 Bool.false (nat_lit 3276799) (ec82752_1634_1_2022 P t i (ec82752_1634_1_611 P) (ec82752_1634_1_659 P) ec82752_1634_1_880 ec82752_1634_1_836 (ec82752_1634_1_2012 P t i ec82752_1634_1_409 (ec82752_1634_1_611 P) (ec82752_1634_1_1311 P) (ec82752_1634_1_2015 P t i)) (ec82752_1634_1_2023 P t i ec82752_1634_1_349 (ec82752_1634_1_659 P) (ec82752_1634_1_1267 P) (ec82752_1634_1_2036 P t i)) (ec82752_1634_1_636 P))) (ec82752_1634_1_2033 P t i ec82752_1634_1_1161 Bool.false (nat_lit 3276799) (ec82752_1634_1_2022 P t i (ec82752_1634_1_108 P) (ec82752_1634_1_611 P) ec82752_1634_1_875 ec82752_1634_1_881 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec82752_1634_1_2014 P t i) (ec82752_1634_1_68 P) ec82752_1634_1_875 (ec82752_1634_1_2024 P t i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_850 (nat_lit 383) (ec82752_1634_1_2025 P t i))) (ec82752_1634_1_2023 P t i ec82752_1634_1_409 (ec82752_1634_1_611 P) (ec82752_1634_1_1311 P) (ec82752_1634_1_2015 P t i)) (ec82752_1634_1_1102 P)))) (ec82752_1634_1_2043 P t i ec82752_1634_1_1130 ec82752_1634_1_1221 Bool.false Bool.false (ec82752_1634_1_2033 P t i ec82752_1634_1_1109 Bool.false (nat_lit 3276799) (ec82752_1634_1_2013 P t i (ec82752_1634_1_617 P) (ec82752_1634_1_70 P) ec82752_1634_1_891 ec82752_1634_1_722 (ec82752_1634_1_2012 P t i ec82752_1634_1_425 (ec82752_1634_1_617 P) (ec82752_1634_1_1329 P) (ec82752_1634_1_2042 P t i)) (ec82752_1634_1_2023 P t i ec82752_1634_1_140 (ec82752_1634_1_70 P) (ec82752_1634_1_1084 P) (ec82752_1634_1_2017 P t i)) (ec82752_1634_1_1016 P))) (ec82752_1634_1_2033 P t i ec82752_1634_1_1217 Bool.false (nat_lit 3276799) (ec82752_1634_1_2022 P t i (ec82752_1634_1_733 P) (ec82752_1634_1_788 P) ec82752_1634_1_1083 ec82752_1634_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec82752_1634_1_2014 P t i) (ec82752_1634_1_659 P) (ec82752_1634_1_70 P) ec82752_1634_1_822 ec82752_1634_1_730 (ec82752_1634_1_2012 P t i ec82752_1634_1_349 (ec82752_1634_1_659 P) (ec82752_1634_1_1267 P) (ec82752_1634_1_2036 P t i)) (ec82752_1634_1_2012 P t i ec82752_1634_1_140 (ec82752_1634_1_70 P) (ec82752_1634_1_1084 P) (ec82752_1634_1_2017 P t i))) (ec82752_1634_1_2023 P t i ec82752_1634_1_199 (ec82752_1634_1_788 P) (ec82752_1634_1_1159 P) (ec82752_1634_1_2038 P t i)) (ec82752_1634_1_1260 P))))) (ec82752_1634_1_2043 P t i ec82752_1634_1_1281 ec82752_1634_1_1321 Bool.true Bool.false (ec82752_1634_1_2043 P t i ec82752_1634_1_1200 ec82752_1634_1_1072 Bool.true Bool.true (ec82752_1634_1_2033 P t i ec82752_1634_1_1191 Bool.true (nat_lit 49) (ec82752_1634_1_2016 P t i (ec82752_1634_1_838 P) (ec82752_1634_1_882 P) ec82752_1634_1_793 ec82752_1634_1_1040 (ec82752_1634_1_2020 P t i (ec82752_1634_1_788 P) ec82752_1634_1_753 (nat_lit 65536) (ec82752_1634_1_2012 P t i ec82752_1634_1_199 (ec82752_1634_1_788 P) (ec82752_1634_1_1159 P) (ec82752_1634_1_2038 P t i))) (ec82752_1634_1_2030 P t i (ec82752_1634_1_759 P) ec82752_1634_1_181 ec82752_1634_1_663 ec82752_1634_1_681 (ec82752_1634_1_2018 P t i) (ec82752_1634_1_2028 P t i (nat_lit 1048576) (ec82752_1634_1_2032 P t i))) (ec82752_1634_1_1291 P))) (ec82752_1634_1_2033 P t i ec82752_1634_1_1064 Bool.true (nat_lit 31512985599) (ec82752_1634_1_2016 P t i ec82752_1634_1_165 (ec82752_1634_1_447 P) ec82752_1634_1_675 ec82752_1634_1_796 (ec82752_1634_1_2020 P t i ec82752_1634_1_124 ec82752_1634_1_643 (nat_lit 18446744073709551616) (ec82752_1634_1_2012 P t i (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2325247921446777754887061506400)) (ec82752_1634_1_2005 P t i))) (ec82752_1634_1_2023 P t i ec82752_1634_1_308 (ec82752_1634_1_447 P) (ec82752_1634_1_1236 P) (ec82752_1634_1_2035 P t i)) (ec82752_1634_1_1801 P)))) (ec82752_1634_1_2043 P t i ec82752_1634_1_1195 ec82752_1634_1_1245 Bool.false Bool.false (ec82752_1634_1_2033 P t i ec82752_1634_1_1189 Bool.false (nat_lit 99) (ec82752_1634_1_2013 P t i (ec82752_1634_1_2027 P t i) (ec82752_1634_1_814 P) ec82752_1634_1_926 ec82752_1634_1_942 (ec82752_1634_1_2012 P t i ec82752_1634_1_480 (ec82752_1634_1_2027 P t i) (ec82752_1634_1_1368 P) (ec82752_1634_1_2034 P t i)) (ec82752_1634_1_2023 P t i ec82752_1634_1_518 (ec82752_1634_1_814 P) (ec82752_1634_1_2019 P t i) (ec82752_1634_1_2041 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec82752_1634_1_2029 P t i) (ec82752_1634_1_773 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.small_shift P t i hi) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.false (ec82752_1634_1_1882 P t i)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_814 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_764 P) (ec82752_1634_1_814 P) (ec82752_1634_1_1225 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec82752_1634_1_814 P) (ec82752_1634_1_764 P) (ec82752_1634_1_778 P))))))) (ec82752_1634_1_2033 P t i ec82752_1634_1_1243 Bool.false (nat_lit 99) (ec82752_1634_1_2013 P t i (ec82752_1634_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_2027 P t i) ec82752_1634_1_491) ec82752_1634_1_988 ec82752_1634_1_1137 (ec82752_1634_1_2012 P t i ec82752_1634_1_559 (ec82752_1634_1_818 P) (ec82752_1634_1_2039 P t i) (ec82752_1634_1_2031 P t i)) (ec82752_1634_1_2030 P t i (ec82752_1634_1_2027 P t i) ec82752_1634_1_491 ec82752_1634_1_917 ec82752_1634_1_735 (ec82752_1634_1_2023 P t i ec82752_1634_1_480 (ec82752_1634_1_2027 P t i) (ec82752_1634_1_1368 P) (ec82752_1634_1_2034 P t i)) (ec82752_1634_1_2024 P t i ec82752_1634_1_456 ec82752_1634_1_700 (nat_lit 1) (ec82752_1634_1_2023 P t i ec82752_1634_1_86 ec82752_1634_1_456 (ec82752_1634_1_950 P) (ec82752_1634_1_2026 P t i)))) (ec82752_1634_1_867 P (ec82752_1634_1_2029 P t i) (ec82752_1634_1_777 P) h))))))))))) (ec82752_1634_1_1410 P ec82752_1634_1_527 Bool.true (nat_lit 3689348814741910323129) (ec82752_1634_1_1404 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_1401 P)) (ec82752_1634_1_1532 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec82752_1634_1_1802 P)) (ec82752_1634_1_1854 P)) (@Eq.refl.{1} Bool Bool.true)

theorem ec82752_1634_1_2045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → (@LT.lt.{0} Real Real.instLT (ec82752_1634_1_1899 P t i) (ec82752_1634_1_774 P) → False) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec82752_1634_1_774 P) (ec82752_1634_1_1899 P t i) (ec82752_1634_1_2044 P t i hi)

theorem ec82752_1634_1_2079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec82752_1634_1_151) (ec82752_1634_1_1910 P C f A t j i) (ec82752_1634_1_774 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec82752_1634_1_151) (ec82752_1634_1_1910 P C f A t j i) (ec82752_1634_1_774 P))) ↦ ec82752_1634_1_2045 P t i hi fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec82752_1634_1_2046 P t i) (ec82752_1634_1_774 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) (Nat.add ec82752_1634_1_1461 ec82752_1634_1_1463) (ec82752_1634_1_1858 P C f A j (ec82752_1634_1_1844 P C f A j (ec82752_1634_1_1847 P C f A j (ec82752_1634_1_1838 P C f A j (ec82752_1634_1_1447 P C f A j ec82752_1634_1_1242 Bool.false (nat_lit 99) (ec82752_1634_1_1763 P C f A j (ec82752_1634_1_867 P (ec82752_1634_1_2064 P C f A j) (ec82752_1634_1_777 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (Nat.add ec82752_1634_1_555 ec82752_1634_1_1074) (ec82752_1634_1_774 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec82752_1634_1_2064 P C f A j)) ec82752_1634_1_297 (Nat.mul (nat_lit 2) ec82752_1634_1_396) (ec82752_1634_1_2065 P C f A t j i) (ec82752_1634_1_2070 P C f A t j i (ec82752_1634_1_2064 P C f A j) ec82752_1634_1_396 (nat_lit 2) (ec82752_1634_1_2069 P C f A t j i ec82752_1634_1_95 (ec82752_1634_1_2064 P C f A j) (ec82752_1634_1_2073 P C f A t j i) (ec82752_1634_1_2068 P C f A t j i))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec82752_1634_1_2071 P C f A t j i ec82752_1634_1_555 ec82752_1634_1_1074 Bool.true Bool.true (ec82752_1634_1_2076 P C f A t j i ec82752_1634_1_502 Bool.true (nat_lit 1) (ec82752_1634_1_2072 P C f A t j i (ec82752_1634_1_774 P) (ec82752_1634_1_2078 P C f A t j i) ec82752_1634_1_281 ec82752_1634_1_327 (ec82752_1634_1_2069 P C f A t j i (nat_lit 1) (ec82752_1634_1_774 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec82752_1634_1_1987 P C f A t j i)) (ec82752_1634_1_2077 P C f A t j i ec82752_1634_1_0 (ec82752_1634_1_2078 P C f A t j i) (ec82752_1634_1_859 P) (ec82752_1634_1_2066 P C f A t j i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec82752_1634_1_2078 P C f A t j i) (ec82752_1634_1_774 P) h))) (ec82752_1634_1_2071 P C f A t j i ec82752_1634_1_883 ec82752_1634_1_601 Bool.false Bool.true (ec82752_1634_1_2076 P C f A t j i ec82752_1634_1_848 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_1634_1_2067 P C f A t j i) (ec82752_1634_1_2078 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_2063 P t i) (ec82752_1634_1_2064 P C f A j)) ec82752_1634_1_343 ec82752_1634_1_644 (ec82752_1634_1_2069 P C f A t j i ec82752_1634_1_0 (ec82752_1634_1_2078 P C f A t j i) (ec82752_1634_1_859 P) (ec82752_1634_1_2066 P C f A t j i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_2067 P C f A t j i) (ec82752_1634_1_2063 P t i) (ec82752_1634_1_2064 P C f A j) ec82752_1634_1_417 ec82752_1634_1_399 (ec82752_1634_1_2077 P C f A t j i ec82752_1634_1_154 (ec82752_1634_1_2063 P t i) (ec82752_1634_1_2075 P C f A t j i) (ec82752_1634_1_2074 P C f A t j i)) (ec82752_1634_1_2077 P C f A t j i ec82752_1634_1_95 (ec82752_1634_1_2064 P C f A j) (ec82752_1634_1_2073 P C f A t j i) (ec82752_1634_1_2068 P C f A t j i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec82752_1634_1_1891 P t i) (ec82752_1634_1_1887 P C f A j)))) (ec82752_1634_1_2072 P C f A t j i (ec82752_1634_1_2046 P t i) (ec82752_1634_1_774 P) ec82752_1634_1_428 ec82752_1634_1_297 (ec82752_1634_1_2070 P C f A t j i (ec82752_1634_1_2063 P t i) ec82752_1634_1_418 (nat_lit 2) (ec82752_1634_1_2069 P C f A t j i ec82752_1634_1_154 (ec82752_1634_1_2063 P t i) (ec82752_1634_1_2075 P C f A t j i) (ec82752_1634_1_2074 P C f A t j i))) (ec82752_1634_1_2065 P C f A t j i) h_1))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec82752_1634_1_2080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec82752_1634_1_151) (ec82752_1634_1_1910 P C f A t j i) (ec82752_1634_1_774 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec82752_1634_1_151) (ec82752_1634_1_1910 P C f A t j i) (ec82752_1634_1_774 P)) (ec82752_1634_1_2079 P C f A t j i hi)

theorem ec82752_1634_1_2081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec82752_1634_1_151) (ec82752_1634_1_111 (ec82752_1634_1_444 (ec82752_1634_1_1883 P t i) (ec82752_1634_1_1889 P C f A j))) (ec82752_1634_1_473 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @LE.le.trans.{0} Real ec82752_1634_1_151 (ec82752_1634_1_111 (ec82752_1634_1_444 (ec82752_1634_1_1883 P t i) (ec82752_1634_1_1889 P C f A j))) (ec82752_1634_1_1910 P C f A t j i) (ec82752_1634_1_473 P) (@abs_add_le.{0} Real Real.lattice Real.instAddCommGroup (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec82752_1634_1_1883 P t i) (ec82752_1634_1_1889 P C f A j)) (ec82752_1634_1_2080 P C f A t j i hi)

theorem ec82752_1634_1_2082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real Real.instLE (ec82752_1634_1_65 (ec82752_1634_1_56 (ec82752_1634_1_1908 P C f A t j i))) (ec82752_1634_1_473 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec82752_1634_1_65 (ec82752_1634_1_56 (ec82752_1634_1_1908 P C f A t j i))) (ec82752_1634_1_473 P)) (@LE.le.{0} Real Real.instLE (ec82752_1634_1_65 (ec82752_1634_1_1926 P C f A t j i)) (ec82752_1634_1_473 P)) ((by (try delta Real.instIntCast); exact (@congrArg.{1, 1} Real Prop (ec82752_1634_1_135 (ec82752_1634_1_1908 P C f A t j i)) (ec82752_1634_1_1926 P C f A t j i) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec82752_1634_1_65 _a) (ec82752_1634_1_473 P)) (@Int.cast_add.{0} Real ec82752_1634_1_54 (ec82752_1634_1_1879 P t i) (ec82752_1634_1_1885 P C f A j))))) (ec82752_1634_1_2081 P C f A t j i hi)

theorem ec82752_1634_1_2083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_461 P) (@OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing k (ec82752_1634_1_1908 P C f A t j i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny.simple (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_461 P) k (ec82752_1634_1_1908 P C f A t j i) (@LT.lt.le.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_1634_1_461 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span_pos P ec82752_1634_1_438)) (ec82752_1634_1_2082 P C f A t j i hi)

theorem ec82752_1634_1_2084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec82752_1634_1_462 P)) (ec82752_1634_1_461 P)) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (ec82752_1634_1_1890 P g i) (ec82752_1634_1_1912 P C f A k t j i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_1890 P g i) (ec82752_1634_1_1912 P C f A k t j i) (ec82752_1634_1_461 P) (ec82752_1634_1_462 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.tiny_reduce P i hi g) (ec82752_1634_1_2083 P C f A k t j i hi)

theorem ec82752_1634_1_2085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real Real.instLE (ec82752_1634_1_161 (ec82752_1634_1_322 P (ec82752_1634_1_462 P)) (ec82752_1634_1_461 P)) (ec82752_1634_1_254 P) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec82752_1634_1_412 P)) (ec82752_1634_1_1890 P g i) (ec82752_1634_1_1912 P C f A k t j i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny.mono (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec82752_1634_1_412 P)) (ec82752_1634_1_1890 P g i) (ec82752_1634_1_1912 P C f A k t j i)) (ec82752_1634_1_254 P) (ec82752_1634_1_161 (ec82752_1634_1_322 P (ec82752_1634_1_462 P)) (ec82752_1634_1_461 P)) (ec82752_1634_1_2084 P C f A g k t j i hi)

theorem ec82752_1634_1_2086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec82752_1634_1_412 P)) (ec82752_1634_1_1890 P g i) (ec82752_1634_1_1912 P C f A k t j i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec82752_1634_1_2085 P C f A g k t j i hi (ec82752_1634_1_1872 P)

theorem ec82752_1634_1_2087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_588 P (ec82752_1634_1_1923 P g i) (ec82752_1634_1_1912 P C f A k t j i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.mpr.{0} (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_588 P (ec82752_1634_1_1923 P g i) (ec82752_1634_1_1912 P C f A k t j i))) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1900 P g i (ec82752_1634_1_1912 P C f A k t j i))) ((by (try delta OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label); exact (@ec82752_1634_1_74 P (ec82752_1634_1_15 P (@Eq.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_1634_1_1881 P i) g (ec82752_1634_1_1890 P g i)) (ec82752_1634_1_1890 P g i) (fun (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_588 P _a (ec82752_1634_1_1912 P C f A k t j i))) (ec82752_1634_1_1927 P g i hi)))) (ec82752_1634_1_2086 P C f A g k t j i hi)

theorem ec82752_1634_1_2088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1924 P C f A g k t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.mpr.{0} (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1924 P C f A g k t j i)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_588 P (ec82752_1634_1_1923 P g i) (ec82752_1634_1_1912 P C f A k t j i))) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1924 P C f A g k t j i)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_588 P (ec82752_1634_1_1923 P g i) (ec82752_1634_1_1912 P C f A k t j i)))) (@ec82752_1634_1_74 P (ec82752_1634_1_1878 P g i) (ec82752_1634_1_1923 P g i) (fun (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_588 P _a (ec82752_1634_1_1912 P C f A k t j i))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.rep.eq_1 P g i))) (ec82752_1634_1_2087 P C f A g k t j i hi)

theorem ec82752_1634_1_2089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1907 P C f A g k t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.mpr.{0} (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1907 P C f A g k t j i)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1924 P C f A g k t j i)) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1907 P C f A g k t j i)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1924 P C f A g k t j i))) (@ec82752_1634_1_74 P (ec82752_1634_1_1907 P C f A g k t j i) (ec82752_1634_1_1924 P C f A g k t j i) (fun (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) _a) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.point.eq_1 P C f A g k t j i))) (ec82752_1634_1_2088 P C f A g k t j i hi)

theorem ec82752_1634_1_2090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i) → And (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1907 P C f A g k t j i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @And.intro (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_254 P) (ec82752_1634_1_1907 P C f A g k t j i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i)) (ec82752_1634_1_2089 P C f A g k t j i hi)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma fits_point (g : Mask P) (k : Fin P.s) (t : ℤ) (j : A.J) :
    FitsLabel (point A g k t j) := by
  exact (fun (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec82752_1634_1_2090 P C f A g k t j i hi (ec82752_1634_1_2011 P C f A g k t j i hi))

/-- Insert pad, repair to the canonical representatives at both ends. -/
lemma padded (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i (jb : A.J × b.I) => b.enc i (point A g k 0 jb.1 P.star) jb.2)
      (fun i jb => b.enc i (point A g k t jb.1 P.star) jb.2)
      (delta P + f ^ 4 + delta P) := by
  let dst (t : ℤ) (i : Label P) (jb : A.J × b.I) :=
    b.mask jb.2 * point A g k t jb.1 i
  have along : CongruentTransport C (dst 0) (dst t) (f ^ 4) :=
    .batch_right fun v => (raw A g k t ht).leftTranslate (fun _ => b.mask v)
  refine (CongruentTransport.trans ?_ along).trans ?_
  · exact .batch fun j => b.of_enc (x := point A g k 0 j) (fits_point A g k 0 j)
  · exact .batch fun j => b.to_enc (x := point A g k t j) (fits_point A g k t j)

/-- Use the shift `-t` at the other end to construct the reverse transport,
as in `ABC.Transport.Hermite.established`. -/
theorem move (k : Fin P.s) (g : Mask P) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    FoldableTransport C b.enc
      (fun j => g * simple k (A.node j))
      (fun j => g * simple k t * simple k (A.node j))
      (delta P + f ^ 4 + delta P) := by
  constructor
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, simple_add]
      using padded b A (u * g) k t ht
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, ← simple_add,
      add_neg_cancel_left]
      using padded b A (u * g * simple k t) k (-t) (by simpa using ht)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec91734_2524_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_387 ec91734_2524_1_419) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_690 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2524_1_414 P u) (ec91734_2524_1_308 P) (@And.right (@LE.le.{0} Real Real.instLE (Real.exp (ec91734_2524_1_153 (ec91734_2524_1_13 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast ((by have ec_h := (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance); (try unfold HAdd.hAdd instHAdd instAddNat OfNat.ofNat instOfNatNat at ec_h); exact ec_h)))))) (ec91734_2524_1_19 P u)) (@LE.le.{0} Real Real.instLE (ec91734_2524_1_19 P u) (ec91734_2524_1_308 P)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.admissible P u h)) (ec91734_2524_1_415 P u))

omit h in
theorem ec91734_2524_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 989999)) ec91734_2524_1_555) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_652 P u ec91734_2524_1_555 Bool.false (nat_lit 989999) (ec91734_2524_1_692 P u h)

omit h in
theorem ec91734_2524_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_577 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_558 ec91734_2524_1_577) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_654 P u ec91734_2524_1_558 ec91734_2524_1_577 Bool.false Bool.true (ec91734_2524_1_698 P u h)

omit h in
theorem ec91734_2524_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_558 ec91734_2524_1_577) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_702 P u h (ec91734_2524_1_760 P u)

omit h in
theorem ec91734_2524_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_598 ec91734_2524_1_626) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_654 P u ec91734_2524_1_598 ec91734_2524_1_626 Bool.true Bool.false (ec91734_2524_1_765 P u h)

omit h in
theorem ec91734_2524_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_598 ec91734_2524_1_626) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_766 P u h (ec91734_2524_1_761 P u)

omit h in
theorem ec91734_2524_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_659 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_643 ec91734_2524_1_659) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_654 P u ec91734_2524_1_643 ec91734_2524_1_659 Bool.true Bool.true (ec91734_2524_1_771 P u h)

omit h in
theorem ec91734_2524_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2524_1_344 u) (ec91734_2524_1_520 P u)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2524_1_344 u) (ec91734_2524_1_520 P u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) (Nat.add ec91734_2524_1_643 ec91734_2524_1_659) (ec91734_2524_1_774 P u h (ec91734_2524_1_768 P u (ec91734_2524_1_701 P u h (ec91734_2524_1_775 P u (ec91734_2524_1_652 P u ec91734_2524_1_581 Bool.false (nat_lit 99) (ec91734_2524_1_735 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec91734_2524_1_777 P u) u (ec91734_2524_1_610 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) (Nat.add ec91734_2524_1_497 ec91734_2524_1_556) (ec91734_2524_1_777 P u) (ec91734_2524_1_1 u) (ec91734_2524_1_207 ec91734_2524_1_17) (Nat.mul (nat_lit 2) ec91734_2524_1_277) (ec91734_2524_1_784 P u ec91734_2524_1_17 (ec91734_2524_1_777 P u) (ec91734_2524_1_782 P u) (ec91734_2524_1_785 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_783 P u) u ec91734_2524_1_277 (nat_lit 2) (ec91734_2524_1_786 P u ec91734_2524_1_79 u (ec91734_2524_1_776 P u) (ec91734_2524_1_780 P u))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec91734_2524_1_793 P u ec91734_2524_1_497 ec91734_2524_1_556 Bool.true Bool.false (ec91734_2524_1_793 P u ec91734_2524_1_367 ec91734_2524_1_347 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_783 P u) (ec91734_2524_1_791 P u) (ec91734_2524_1_358 u) ec91734_2524_1_212 ec91734_2524_1_271 (ec91734_2524_1_786 P u (nat_lit 1) (ec91734_2524_1_791 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec91734_2524_1_788 P u)) (ec91734_2524_1_784 P u ec91734_2524_1_38 (ec91734_2524_1_358 u) (ec91734_2524_1_778 P u) (ec91734_2524_1_792 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_2524_1_790 P u) (ec91734_2524_1_344 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_2524_1_344 u) (ec91734_2524_1_790 P u) h_1) (ec91734_2524_1_789 P u).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2524_1_783 P u) (ec91734_2524_1_777 P u) (ec91734_2524_1_791 P u) ec91734_2524_1_250 ec91734_2524_1_239 (ec91734_2524_1_786 P u ec91734_2524_1_17 (ec91734_2524_1_777 P u) (ec91734_2524_1_782 P u) (ec91734_2524_1_785 P u)) (ec91734_2524_1_784 P u (nat_lit 1) (ec91734_2524_1_791 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec91734_2524_1_788 P u)) (ec91734_2524_1_789 P u).2)) (ec91734_2524_1_793 P u ec91734_2524_1_395 ec91734_2524_1_417 Bool.false Bool.false (ec91734_2524_1_781 P u (ec91734_2524_1_358 u) (ec91734_2524_1_336 u) ec91734_2524_1_272 ec91734_2524_1_290 (ec91734_2524_1_786 P u ec91734_2524_1_38 (ec91734_2524_1_358 u) (ec91734_2524_1_778 P u) (ec91734_2524_1_792 P u)) (ec91734_2524_1_784 P u ec91734_2524_1_145 (ec91734_2524_1_336 u) (ec91734_2524_1_787 P u) (ec91734_2524_1_779 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2524_1_336 u)).2) (ec91734_2524_1_781 P u (ec91734_2524_1_336 u) (ec91734_2524_1_1 u) ec91734_2524_1_291 ec91734_2524_1_292 (ec91734_2524_1_786 P u ec91734_2524_1_145 (ec91734_2524_1_336 u) (ec91734_2524_1_787 P u) (ec91734_2524_1_779 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_783 P u) u ec91734_2524_1_280 (nat_lit 2) (ec91734_2524_1_784 P u ec91734_2524_1_79 u (ec91734_2524_1_776 P u) (ec91734_2524_1_780 P u))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2524_1_336 u) u Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2524_1_283 u Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma shift : exp (2 * u) ≤ exp (costBound P u ^ 100 * P.H) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91734_2524_1_344 u) (ec91734_2524_1_520 P u)) (ec91734_2524_1_794 P u h))

omit h in
@[reducible] noncomputable def ec91734_2642_1_123 :
    Nat :=
  Nat.add ec91734_2642_1_74 ec91734_2642_1_94

omit h in
theorem ec91734_2642_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_114 P) ec91734_2642_1_74 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_114 P) ec91734_2642_1_94 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_114 P) (Nat.add ec91734_2642_1_74 ec91734_2642_1_94) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2642_1_114 P) ec91734_2642_1_74 ec91734_2642_1_94

omit h in
theorem ec91734_2642_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2642_1_147 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2642_1_156 P).1 (ec91734_2642_1_149 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_137 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91734_2642_1_142 P) (ec91734_2642_1_20 P))

omit h in
theorem ec91734_2642_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2642_1_124 P) u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ (ec91734_2642_1_143 P u).1 ((ec91734_2642_1_121 P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 68) ec91734_2642_1_42 (ec91734_2642_1_164 P) (Nat.add ec91734_2642_1_90 ec91734_2642_1_100) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_116 P) (nat_lit 0) (ec91734_2642_1_49 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2642_1_176 P)) (ec91734_2642_1_179 P (nat_lit 1) (ec91734_2642_1_116 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec91734_2642_1_288 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2642_1_176 P) ec91734_2642_1_90 ec91734_2642_1_100 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2642_1_176 P) ec91734_2642_1_79 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2642_1_176 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_34 P) (nat_lit 0) ec91734_2642_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2642_1_176 P)) (ec91734_2642_1_175 P ec91734_2642_1_11 (ec91734_2642_1_34 P) (ec91734_2642_1_140 P) (ec91734_2642_1_177 P)) (ec91734_2642_1_413 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2642_1_176 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec91734_2642_1_34 P)) (ec91734_2642_1_116 P) ec91734_2642_1_84 ec91734_2642_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2642_1_176 P) (ec91734_2642_1_34 P) ec91734_2642_1_76 (nat_lit 16) (ec91734_2642_1_179 P ec91734_2642_1_11 (ec91734_2642_1_34 P) (ec91734_2642_1_140 P) (ec91734_2642_1_177 P))) (ec91734_2642_1_175 P (nat_lit 1) (ec91734_2642_1_116 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec91734_2642_1_288 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2642_1_116 P) (ec91734_2642_1_34 P) Bool.false (nat_lit 16) (nat_lit 0) (ec91734_2642_1_111 P)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_168 P) u (ec91734_2642_1_292 P) (ec91734_2642_1_211 P u h))

omit h in
theorem ec91734_2642_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_343 ec91734_2642_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_599 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91734_2642_1_126 P) (ec91734_2642_1_38 P) Bool.false (nat_lit 1) (nat_lit 2) (ec91734_2642_1_171 P) (@Eq.refl.{1} Bool Bool.true)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec91734_2642_1_35 (ec91734_2642_1_95 P) ec91734_2642_1_123 (ec91734_2642_1_38 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2642_1_72 (nat_lit 0) (ec91734_2642_1_200 P) (ec91734_2642_1_118 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2642_1_191 P Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2642_1_114 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec91734_2642_1_53 (ec91734_2642_1_118 P) (ec91734_2642_1_244 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_103 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2642_1_415 P) (ec91734_2642_1_21 P))) (ec91734_2642_1_335 P))))

omit h in
theorem ec91734_2642_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 2064376029183999)) ec91734_2642_1_371) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_371 Bool.false (nat_lit 2064376029183999) (ec91734_2642_1_608 P u)

omit h in
theorem ec91734_2642_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_390 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_372 ec91734_2642_1_390) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_372 ec91734_2642_1_390 Bool.false Bool.true (ec91734_2642_1_613 P u)

omit h in
theorem ec91734_2642_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_231 ec91734_2642_1_259) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_636 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2642_1_168 P) u (ec91734_2642_1_211 P u h) (ec91734_2642_1_292 P))

omit h in
theorem ec91734_2642_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_325) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_431 P u ec91734_2642_1_325 Bool.false (nat_lit 1638399) (ec91734_2642_1_637 P u h)

omit h in
theorem ec91734_2642_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_354 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_329 ec91734_2642_1_354) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_432 P u ec91734_2642_1_329 ec91734_2642_1_354 Bool.false Bool.false (ec91734_2642_1_645 P u h)

omit h in
theorem ec91734_2642_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_332 ec91734_2642_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_659 P u ((ec91734_2642_1_143 P u).2.2.2.2.2.2.2.2.2.2.1 (ec91734_2642_1_442 P u h))

omit h in
theorem ec91734_2642_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_364) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_431 P u ec91734_2642_1_364 Bool.false (nat_lit 1638399) (ec91734_2642_1_661 P u h)

omit h in
theorem ec91734_2642_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_274 ec91734_2642_1_322) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_688 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2642_1_154 P u)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_154 P u) (ec91734_2642_1_442 P u h)))

omit h in
theorem ec91734_2642_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 24)) ec91734_2642_1_361) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_431 P u ec91734_2642_1_361 Bool.true (nat_lit 24) (ec91734_2642_1_689 P u h)

omit h in
theorem ec91734_2642_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_216 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_362 ec91734_2642_1_216) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_432 P u ec91734_2642_1_362 ec91734_2642_1_216 Bool.true Bool.true (ec91734_2642_1_693 P u h)

omit h in
theorem ec91734_2642_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_279 ec91734_2642_1_302) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_705 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2642_1_126 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec91734_2642_1_33 (ec91734_2642_1_170 P) (Nat.add ec91734_2642_1_83 ec91734_2642_1_101) (ec91734_2642_1_126 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_48 (nat_lit 1)) (nat_lit 0) (ec91734_2642_1_187 P (nat_lit 1) (ec91734_2642_1_126 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2642_1_294 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2642_1_185 P)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2642_1_185 P) ec91734_2642_1_83 ec91734_2642_1_101 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2642_1_185 P) (ec91734_2642_1_38 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2642_1_70 (nat_lit 0) (ec91734_2642_1_186 P ec91734_2642_1_7 (ec91734_2642_1_38 P) (ec91734_2642_1_148 P) (ec91734_2642_1_188 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2642_1_185 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec91734_2642_1_35 (ec91734_2642_1_95 P) ec91734_2642_1_123 (ec91734_2642_1_38 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2642_1_72 (nat_lit 0) (ec91734_2642_1_200 P) (ec91734_2642_1_118 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_2642_1_191 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2642_1_114 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec91734_2642_1_53 (ec91734_2642_1_118 P) (ec91734_2642_1_244 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2642_1_103 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_2642_1_15 P) ec91734_2642_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1 (ec91734_2642_1_21 P))) (ec91734_2642_1_335 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2642_1_185 P) (ec91734_2642_1_141 P) (ec91734_2642_1_38 P) ec91734_2642_1_69 ec91734_2642_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2642_1_185 P) (ec91734_2642_1_126 P) ec91734_2642_1_63 (nat_lit 2) (ec91734_2642_1_186 P (nat_lit 1) (ec91734_2642_1_126 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2642_1_294 P))) (ec91734_2642_1_187 P ec91734_2642_1_7 (ec91734_2642_1_38 P) (ec91734_2642_1_148 P) (ec91734_2642_1_188 P)) (ec91734_2642_1_227 P)))))

omit h in
theorem ec91734_2642_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 31499878374)) ec91734_2642_1_357) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_357 Bool.true (nat_lit 31499878374) (ec91734_2642_1_707 P u)

omit h in
theorem ec91734_2642_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_358 ec91734_2642_1_365) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_358 ec91734_2642_1_365 Bool.true Bool.false (ec91734_2642_1_709 P u)

omit h in
theorem ec91734_2642_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_306 ec91734_2642_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_714 P u ((ec91734_2642_1_156 P).2.2.2.2.2.2.2.2.2.2.1 (ec91734_2642_1_292 P))

omit h in
theorem ec91734_2642_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_353) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_353 Bool.false (nat_lit 1638399) (ec91734_2642_1_715 P u)

omit h in
theorem ec91734_2642_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_362 ec91734_2642_1_216) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_695 P u h (ec91734_2642_1_619 P u)

omit h in
theorem ec91734_2642_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_360 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_378 ec91734_2642_1_360) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_432 P u ec91734_2642_1_378 ec91734_2642_1_360 Bool.true Bool.true (ec91734_2642_1_718 P u h)

omit h in
theorem ec91734_2642_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_358 ec91734_2642_1_365) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_710 P u (ec91734_2642_1_667 P u h)

omit h in
theorem ec91734_2642_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_329 ec91734_2642_1_354) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_654 P u h (ec91734_2642_1_717 P u)

omit h in
theorem ec91734_2642_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_404 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_383 ec91734_2642_1_404) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_432 P u ec91734_2642_1_383 ec91734_2642_1_404 Bool.false Bool.true (ec91734_2642_1_730 P u h)

omit h in
theorem ec91734_2642_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_372 ec91734_2642_1_390) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_620 P u (ec91734_2642_1_729 P u h)

omit h in
theorem ec91734_2642_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_378 ec91734_2642_1_360) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_719 P u h (ec91734_2642_1_733 P u)

omit h in
theorem ec91734_2642_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_394 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_393 ec91734_2642_1_394) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_432 P u ec91734_2642_1_393 ec91734_2642_1_394 Bool.true Bool.false (ec91734_2642_1_739 P u h)

omit h in
theorem ec91734_2642_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_407 ec91734_2642_1_401) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_724 P u (ec91734_2642_1_731 P u)

omit h in
theorem ec91734_2642_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_440 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_439 ec91734_2642_1_440) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_439 ec91734_2642_1_440 Bool.false Bool.true (ec91734_2642_1_741 P u)

omit h in
theorem ec91734_2642_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_383 ec91734_2642_1_404) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_732 P u h (ec91734_2642_1_735 P u h)

omit h in
theorem ec91734_2642_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_393 ec91734_2642_1_394) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_740 P u h (ec91734_2642_1_738 P u)

omit h in
theorem ec91734_2642_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_414 ec91734_2642_1_420) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_432 P u ec91734_2642_1_414 ec91734_2642_1_420 Bool.true Bool.false (ec91734_2642_1_745 P u h)

omit h in
theorem ec91734_2642_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_414 ec91734_2642_1_420) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_746 P u h (ec91734_2642_1_744 P u)

omit h in
theorem ec91734_2642_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_443 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_441 ec91734_2642_1_443) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2642_1_432 P u ec91734_2642_1_441 ec91734_2642_1_443 Bool.true Bool.true (ec91734_2642_1_747 P u h)

omit h in
theorem ec91734_2642_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2642_1_161 P u) (ec91734_2642_1_129 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2642_1_161 P u) (ec91734_2642_1_129 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u) (Nat.add ec91734_2642_1_441 ec91734_2642_1_443) (ec91734_2642_1_748 P u h (ec91734_2642_1_742 P u (ec91734_2642_1_750 P u ec91734_2642_1_402 ec91734_2642_1_416 Bool.true Bool.true (ec91734_2642_1_750 P u ec91734_2642_1_376 ec91734_2642_1_387 Bool.true Bool.false (ec91734_2642_1_750 P u ec91734_2642_1_318 ec91734_2642_1_326 Bool.true Bool.false (ec91734_2642_1_431 P u ec91734_2642_1_314 Bool.true (nat_lit 24) (ec91734_2642_1_665 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_2642_1_129 P) (ec91734_2642_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_2642_1_749 P u) (ec91734_2642_1_129 P) h_1) (ec91734_2642_1_128 P).1))) (ec91734_2642_1_651 P u)) (ec91734_2642_1_720 P u)) (ec91734_2642_1_743 P u h)))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma strip_le : strip P.s u ≤ delta P := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91734_2642_1_161 P u) (ec91734_2642_1_129 P)) (ec91734_2642_1_751 P u h))

omit h in
theorem ec91734_2864_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.ABC.Transport.Expansion.strip (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) u) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.delta P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.strip_le P u h

omit h in
theorem ec91734_2864_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_915 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_1 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2864_1_915 P) (ec91734_2864_1_1 P u) (ec91734_2864_1_67 P u h) (ec91734_2864_1_920 P)

omit h in
theorem ec91734_2864_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_170 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_789 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2864_1_170 P u) (ec91734_2864_1_789 P) (ec91734_2864_1_63 P u h) (ec91734_2864_1_978 P u)

omit h in
theorem ec91734_2864_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_1 P u) ec91734_2864_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ (ec91734_2864_1_556 P u).1 (ec91734_2864_1_1330 P u h)

omit h in
theorem ec91734_2864_1_1874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) ec91734_2864_1_1435 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1072 ec91734_2864_1_1435) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1722 P u ec91734_2864_1_1072 ec91734_2864_1_1435 Bool.false Bool.true (ec91734_2864_1_1721 P u ec91734_2864_1_1042 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1715 P u) (ec91734_2864_1_170 P u) (ec91734_2864_1_789 P) ec91734_2864_1_643 ec91734_2864_1_696 (ec91734_2864_1_1713 P u ec91734_2864_1_25 (ec91734_2864_1_170 P u) (ec91734_2864_1_1398 P u) (ec91734_2864_1_1836 P u)) (ec91734_2864_1_1826 P u) (ec91734_2864_1_63 P u h)))

omit h in
theorem ec91734_2864_1_1901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_888 ec91734_2864_1_775) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1896 P u (ec91734_2864_1_1331 P u h)

omit h in
theorem ec91734_2864_1_1909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2864_1_1236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1704 P u ec91734_2864_1_1236 Bool.false (nat_lit 3) (ec91734_2864_1_1901 P u h)

omit h in
theorem ec91734_2864_1_1917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) ec91734_2864_1_852 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1250 ec91734_2864_1_852) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1250 ec91734_2864_1_852 Bool.false Bool.true (ec91734_2864_1_1909 P u h)

omit h in
theorem ec91734_2864_1_1970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1254 ec91734_2864_1_853) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1254 ec91734_2864_1_853 Bool.false Bool.true (ec91734_2864_1_1670 P u ec91734_2864_1_1234 Bool.false (nat_lit 99) (ec91734_2864_1_1665 P u (ec91734_2864_1_945 P) (ec91734_2864_1_102 P u) ec91734_2864_1_898 ec91734_2864_1_805 (ec91734_2864_1_1662 P u ec91734_2864_1_378 (ec91734_2864_1_945 P) (ec91734_2864_1_1408 P u) (ec91734_2864_1_1813 P u)) (ec91734_2864_1_1661 P u ec91734_2864_1_94 (ec91734_2864_1_102 P u) (ec91734_2864_1_982 P u) (ec91734_2864_1_1830 P u)) (ec91734_2864_1_1331 P u h))) (ec91734_2864_1_1670 P u ec91734_2864_1_799 Bool.true (nat_lit 7378697629483820646329) (ec91734_2864_1_1667 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1663 P u)) (ec91734_2864_1_1841 P u) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2864_1_1980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1297 ec91734_2864_1_1351) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1297 ec91734_2864_1_1351 Bool.false Bool.false (ec91734_2864_1_1703 P u (ec91734_2864_1_821 P) (ec91734_2864_1_103 P) ec91734_2864_1_1038 ec91734_2864_1_828 (ec91734_2864_1_1705 P u (ec91734_2864_1_798 P) ec91734_2864_1_1011 (nat_lit 2) (ec91734_2864_1_1697 P u ec91734_2864_1_642 (ec91734_2864_1_798 P) (ec91734_2864_1_1683 P u) (ec91734_2864_1_1696 P u))) (ec91734_2864_1_1699 P u ec91734_2864_1_200 (ec91734_2864_1_103 P) (ec91734_2864_1_1105 P u) (ec91734_2864_1_1846 P u)) (ec91734_2864_1_1337 P)) (ec91734_2864_1_1704 P u ec91734_2864_1_1329 Bool.false (nat_lit 1) (ec91734_2864_1_1701 P u (ec91734_2864_1_330 P u) (ec91734_2864_1_837 P) ec91734_2864_1_957 ec91734_2864_1_995 (ec91734_2864_1_1697 P u ec91734_2864_1_572 (ec91734_2864_1_330 P u) (ec91734_2864_1_1646 P u) (ec91734_2864_1_1806 P u)) (ec91734_2864_1_1699 P u ec91734_2864_1_618 (ec91734_2864_1_837 P) (ec91734_2864_1_1674 P u) (ec91734_2864_1_1793 P u)) (ec91734_2864_1_1338 P u h)))

omit h in
theorem ec91734_2864_1_1982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) ec91734_2864_1_1567 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1406 ec91734_2864_1_1567) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1406 ec91734_2864_1_1567 Bool.true Bool.true (ec91734_2864_1_1970 P u h)

omit h in
theorem ec91734_2864_1_2014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_999 ec91734_2864_1_835) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2013 P u (ec91734_2864_1_1331 P u h)

omit h in
theorem ec91734_2864_1_2020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 399)) ec91734_2864_1_1276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1276 Bool.false (nat_lit 399) (ec91734_2864_1_2014 P u h)

omit h in
theorem ec91734_2864_1_2038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1250 ec91734_2864_1_852) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1917 P u h (ec91734_2864_1_1704 P u ec91734_2864_1_776 Bool.true (nat_lit 295147905179352825855) (ec91734_2864_1_1706 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_755 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1695 P u)) (ec91734_2864_1_1699 P u ec91734_2864_1_5 ec91734_2864_1_134 (ec91734_2864_1_800 P u) (ec91734_2864_1_1851 P u)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2864_1_2045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) ec91734_2864_1_1563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1404 ec91734_2864_1_1563) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1404 ec91734_2864_1_1563 Bool.true Bool.false (ec91734_2864_1_2038 P u h)

omit h in
theorem ec91734_2864_1_2090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_936 ec91734_2864_1_869) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2024 P u (ec91734_2864_1_139 (ec91734_2864_1_656 P u) (ec91734_2864_1_1134 P u) ((ec91734_2864_1_557 P u).1 (ec91734_2864_1_1330 P u h)) (ec91734_2864_1_274 (ec91734_2864_1_1468 P u) (Nat.add ec91734_2864_1_932 ec91734_2864_1_533) (ec91734_2864_1_656 P u) (ec91734_2864_1_1134 P u) ec91734_2864_1_500 ec91734_2864_1_334 (ec91734_2864_1_1678 P u) (ec91734_2864_1_1759 P u) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_2864_1_1480 P u ec91734_2864_1_932 ec91734_2864_1_533 Bool.false Bool.false (ec91734_2864_1_1807 P u) (ec91734_2864_1_1483 P u (ec91734_2864_1_814 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_401 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2864_1_1475 P u) (ec91734_2864_1_789 P) ec91734_2864_1_401 (ec91734_2864_1_1731 P u)) (ec91734_2864_1_1481 P u) (ec91734_2864_1_1708 P)))))

omit h in
theorem ec91734_2864_1_2093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1267) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1267 Bool.false (nat_lit 99) (ec91734_2864_1_2090 P u h)

omit h in
theorem ec91734_2864_1_2096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1428 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1283 ec91734_2864_1_1428) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1283 ec91734_2864_1_1428 Bool.false Bool.true (ec91734_2864_1_2093 P u h)

omit h in
theorem ec91734_2864_1_2100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1271 ec91734_2864_1_1517) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1902 P u (ec91734_2864_1_1980 P u h)

omit h in
theorem ec91734_2864_1_2107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) ec91734_2864_1_1557 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1572 ec91734_2864_1_1557) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1572 ec91734_2864_1_1557 Bool.false Bool.true (ec91734_2864_1_2100 P u h)

omit h in
theorem ec91734_2864_1_2112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1072 ec91734_2864_1_1435) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1874 P u h (ec91734_2864_1_2005 P u)

omit h in
theorem ec91734_2864_1_2119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) ec91734_2864_1_1614 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1513 ec91734_2864_1_1614) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1722 P u ec91734_2864_1_1513 ec91734_2864_1_1614 Bool.true Bool.true (ec91734_2864_1_2112 P u h)

omit h in
theorem ec91734_2864_1_2151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1406 ec91734_2864_1_1567) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1982 P u h (ec91734_2864_1_2044 P u)

omit h in
theorem ec91734_2864_1_2156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) ec91734_2864_1_1675 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1644 ec91734_2864_1_1675 Bool.true Bool.true (ec91734_2864_1_2151 P u h)

omit h in
theorem ec91734_2864_1_2159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1284 ec91734_2864_1_1293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2056 P u (ec91734_2864_1_2020 P u h)

omit h in
theorem ec91734_2864_1_2168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1404 ec91734_2864_1_1563) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2045 P u h (ec91734_2864_1_2130 P u)

omit h in
theorem ec91734_2864_1_2175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) ec91734_2864_1_1687 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1642 ec91734_2864_1_1687) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1642 ec91734_2864_1_1687 Bool.true Bool.true (ec91734_2864_1_2168 P u h)

omit h in
theorem ec91734_2864_1_2177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1396 ec91734_2864_1_1505) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1927 P u (ec91734_2864_1_2159 P u h)

omit h in
theorem ec91734_2864_1_2179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1602 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1589 ec91734_2864_1_1602) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1589 ec91734_2864_1_1602 Bool.false Bool.true (ec91734_2864_1_2177 P u h)

omit h in
theorem ec91734_2864_1_2191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1283 ec91734_2864_1_1428) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2096 P u h (ec91734_2864_1_2153 P u)

omit h in
theorem ec91734_2864_1_2192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1534 ec91734_2864_1_1615) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1534 ec91734_2864_1_1615 Bool.true Bool.false (ec91734_2864_1_2191 P u h)

omit h in
theorem ec91734_2864_1_2200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1534 ec91734_2864_1_1615) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2192 P u h (ec91734_2864_1_2157 P u)

omit h in
theorem ec91734_2864_1_2201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1711 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1692 ec91734_2864_1_1711 Bool.true Bool.true (ec91734_2864_1_2200 P u h)

omit h in
theorem ec91734_2864_1_2209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1347 ec91734_2864_1_1262) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1347 ec91734_2864_1_1262 Bool.false Bool.true (ec91734_2864_1_1670 P u ec91734_2864_1_1327 Bool.false (nat_lit 49) (ec91734_2864_1_1665 P u (ec91734_2864_1_330 P u) (ec91734_2864_1_837 P) ec91734_2864_1_975 ec91734_2864_1_988 (ec91734_2864_1_1662 P u ec91734_2864_1_592 (ec91734_2864_1_330 P u) (ec91734_2864_1_1547 P u) (ec91734_2864_1_1801 P u)) (ec91734_2864_1_1661 P u ec91734_2864_1_619 (ec91734_2864_1_837 P) (ec91734_2864_1_1568 P u) (ec91734_2864_1_1782 P u)) (ec91734_2864_1_1338 P u h))) (ec91734_2864_1_2205 P u)

omit h in
theorem ec91734_2864_1_2213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1335 ec91734_2864_1_1511) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1335 ec91734_2864_1_1511 Bool.false Bool.true (ec91734_2864_1_1670 P u ec91734_2864_1_1309 Bool.false (nat_lit 24) (ec91734_2864_1_1666 P u (ec91734_2864_1_821 P) (ec91734_2864_1_103 P) ec91734_2864_1_1036 ec91734_2864_1_860 (ec91734_2864_1_1671 P u (ec91734_2864_1_798 P) ec91734_2864_1_1010 (nat_lit 2) (ec91734_2864_1_1662 P u ec91734_2864_1_651 (ec91734_2864_1_798 P) (ec91734_2864_1_1610 P u) (ec91734_2864_1_1664 P u))) (ec91734_2864_1_1661 P u ec91734_2864_1_335 (ec91734_2864_1_103 P) (ec91734_2864_1_1352 P u) (ec91734_2864_1_1819 P u)) (ec91734_2864_1_1337 P))) (ec91734_2864_1_2209 P u h)

omit h in
theorem ec91734_2864_1_2214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1486 ec91734_2864_1_1585) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2026 P u (ec91734_2864_1_2213 P u h)

omit h in
theorem ec91734_2864_1_2217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2156 P u h (ec91734_2864_1_2214 P u h)

omit h in
theorem ec91734_2864_1_2219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_901 P u) (ec91734_2864_1_684 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1937 P u (ec91734_2864_1_2217 P u h)

omit h in
theorem ec91734_2864_1_2220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_661 P u) (ec91734_2864_1_263 P u) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_661 P u) (ec91734_2864_1_263 P u)) (ec91734_2864_1_684 P u) (ec91734_2864_1_901 P u) (ec91734_2864_1_151 (ec91734_2864_1_661 P u) (ec91734_2864_1_170 P u) (ec91734_2864_1_1394 P u h)) (ec91734_2864_1_2219 P u h)

omit h in
theorem ec91734_2864_1_2221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_263 P u) (ec91734_2864_1_661 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91734_2864_1_661 P u) (ec91734_2864_1_263 P u) (ec91734_2864_1_2220 P u h)

omit h in
theorem ec91734_2864_1_2222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add ec91734_2864_1_510 ec91734_2864_1_576) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1655 P u (ec91734_2864_1_263 P u) (ec91734_2864_1_661 P u) ec91734_2864_1_510 ec91734_2864_1_576 (ec91734_2864_1_1659 P u (ec91734_2864_1_170 P u) ec91734_2864_1_415 (nat_lit 4) (ec91734_2864_1_1652 P u (nat_lit 1) (ec91734_2864_1_170 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec91734_2864_1_1804 P u))) (ec91734_2864_1_1651 P u ec91734_2864_1_88 (ec91734_2864_1_661 P u) (ec91734_2864_1_1510 P u) (ec91734_2864_1_1784 P u)) (ec91734_2864_1_2221 P u h)

omit h in
theorem ec91734_2864_1_2223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add ec91734_2864_1_1074 ec91734_2864_1_846) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1656 P u ec91734_2864_1_1074 ec91734_2864_1_846 Bool.false Bool.true (ec91734_2864_1_1658 P u ec91734_2864_1_1040 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_1653 P u) (ec91734_2864_1_1504 P u) (ec91734_2864_1_1497 P u) ec91734_2864_1_609 ec91734_2864_1_752 (ec91734_2864_1_1652 P u ec91734_2864_1_205 (ec91734_2864_1_1504 P u) (ec91734_2864_1_1535 P u) (ec91734_2864_1_1654 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1653 P u) (ec91734_2864_1_1487 P u) (ec91734_2864_1_170 P u) ec91734_2864_1_529 ec91734_2864_1_382 (ec91734_2864_1_1651 P u ec91734_2864_1_13 (ec91734_2864_1_1487 P u) (ec91734_2864_1_467 P u) (ec91734_2864_1_1800 P u)) (ec91734_2864_1_1809 P u)) (ec91734_2864_1_1496 P u))) (ec91734_2864_1_2222 P u h)

omit h in
theorem ec91734_2864_1_2224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1589 ec91734_2864_1_1602) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2179 P u h (ec91734_2864_1_2218 P u)

omit h in
theorem ec91734_2864_1_2225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2201 P u h (ec91734_2864_1_2224 P u h)

omit h in
theorem ec91734_2864_1_2226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_1126 P) (ec91734_2864_1_1440 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2068 P u (ec91734_2864_1_2225 P u h)

omit h in
theorem ec91734_2864_1_2227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_1430 P u) (ec91734_2864_1_843 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2074 P u (ec91734_2864_1_2226 P u h)

omit h in
theorem ec91734_2864_1_2228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_843 P) (ec91734_2864_1_1430 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91734_2864_1_1430 P u) (ec91734_2864_1_843 P) (ec91734_2864_1_2227 P u h)

omit h in
theorem ec91734_2864_1_2229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_763 ec91734_2864_1_824) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1717 P u (ec91734_2864_1_843 P) (ec91734_2864_1_1430 P u) ec91734_2864_1_763 ec91734_2864_1_824 (ec91734_2864_1_1720 P u (ec91734_2864_1_789 P) ec91734_2864_1_715 (nat_lit 8) (ec91734_2864_1_1713 P u ec91734_2864_1_203 (ec91734_2864_1_789 P) (ec91734_2864_1_1529 P u) (ec91734_2864_1_1818 P u))) (ec91734_2864_1_1798 P u) (ec91734_2864_1_2228 P u h)

omit h in
theorem ec91734_2864_1_2230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.mul (Nat.succ (nat_lit 2)) ec91734_2864_1_1141) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1721 P u ec91734_2864_1_1141 Bool.true (nat_lit 2) (ec91734_2864_1_2229 P u h)

omit h in
theorem ec91734_2864_1_2231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1305 ec91734_2864_1_1197) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1946 P u (ec91734_2864_1_2230 P u h)

omit h in
theorem ec91734_2864_1_2232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1495 ec91734_2864_1_1489) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2135 P u (ec91734_2864_1_2231 P u h)

omit h in
theorem ec91734_2864_1_2233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1513 ec91734_2864_1_1614) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2119 P u h (ec91734_2864_1_2232 P u h)

omit h in
theorem ec91734_2864_1_2234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_2864_1_1464 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2864_1_656 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) (Nat.add ec91734_2864_1_1513 ec91734_2864_1_1614) (ec91734_2864_1_1464 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2864_1_656 P u)) (ec91734_2864_1_601 ec91734_2864_1_406) (Nat.mul (nat_lit 4) ec91734_2864_1_747) (ec91734_2864_1_1714 P u ec91734_2864_1_406 (ec91734_2864_1_1464 P u) (ec91734_2864_1_1586 P u) (ec91734_2864_1_1799 P u)) (ec91734_2864_1_1720 P u (ec91734_2864_1_656 P u) ec91734_2864_1_747 (nat_lit 4) (ec91734_2864_1_1713 P u ec91734_2864_1_327 (ec91734_2864_1_656 P u) (ec91734_2864_1_1559 P u) (ec91734_2864_1_1808 P u))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec91734_2864_1_2233 P u h)

omit h in
theorem ec91734_2864_1_2235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1464 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec91734_2864_1_656 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2141 P u (ec91734_2864_1_2234 P u h)

omit h in
theorem ec91734_2864_1_2236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1075 ec91734_2864_1_1375) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2154 P u (ec91734_2864_1_2235 P u h)

omit h in
theorem ec91734_2864_1_2237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1498) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1498 Bool.false (nat_lit 99) (ec91734_2864_1_2236 P u h)

omit h in
theorem ec91734_2864_1_2238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1425 ec91734_2864_1_1502) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2051 P u (ec91734_2864_1_2237 P u h)

omit h in
theorem ec91734_2864_1_2239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1613 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1592 ec91734_2864_1_1613) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1592 ec91734_2864_1_1613 Bool.false Bool.false (ec91734_2864_1_2238 P u h)

omit h in
theorem ec91734_2864_1_2262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_2246 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_2242 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_2864_1_2246 P u) (ec91734_2864_1_2242 P u) (ec91734_2864_1_2261 P u h_1) (ec91734_2864_1_1394 P u h)

omit h in
theorem ec91734_2864_1_2287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec91734_2864_1_2258 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_2258 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1180591620717411303580) ec91734_2864_1_678 (ec91734_2864_1_1691 P u) (Nat.add ec91734_2864_1_1642 ec91734_2864_1_1687) (ec91734_2864_1_2175 P u h (ec91734_2864_1_2107 P u h (ec91734_2864_1_1700 P u ec91734_2864_1_1213 ec91734_2864_1_1500 Bool.true Bool.true (ec91734_2864_1_2276 P u ec91734_2864_1_1143 Bool.true (nat_lit 1) (ec91734_2864_1_1932 P u (ec91734_2864_1_2262 P u h h_1))) (ec91734_2864_1_2208 P u (ec91734_2864_1_2276 P u ec91734_2864_1_1280 Bool.false (nat_lit 1) (ec91734_2864_1_1701 P u (ec91734_2864_1_2265 P u) (ec91734_2864_1_2267 P u) ec91734_2864_1_871 ec91734_2864_1_963 (ec91734_2864_1_1697 P u ec91734_2864_1_298 (ec91734_2864_1_2265 P u) (ec91734_2864_1_1253 P u) (ec91734_2864_1_1838 P u)) (ec91734_2864_1_1699 P u ec91734_2864_1_572 (ec91734_2864_1_2267 P u) (ec91734_2864_1_1646 P u) (ec91734_2864_1_1806 P u)) (ec91734_2864_1_139 (ec91734_2864_1_2269 P u) (ec91734_2864_1_2268 P u) (ec91734_2864_1_2263 P u h_1) (ec91734_2864_1_274 (ec91734_2864_1_1621 P u) (Nat.add ec91734_2864_1_926 ec91734_2864_1_519) (ec91734_2864_1_2269 P u) (ec91734_2864_1_2268 P u) ec91734_2864_1_500 ec91734_2864_1_334 (ec91734_2864_1_2271 P u ec91734_2864_1_85 (ec91734_2864_1_2269 P u) (ec91734_2864_1_2270 P u) (ec91734_2864_1_2275 P u)) (ec91734_2864_1_2266 P u (nat_lit 1) (ec91734_2864_1_2268 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_2272 P u)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_2264 P u) ec91734_2864_1_926 ec91734_2864_1_519 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_2264 P u) (ec91734_2864_1_2269 P u) (ec91734_2864_1_1497 P u) ec91734_2864_1_514 ec91734_2864_1_679 (ec91734_2864_1_2266 P u ec91734_2864_1_85 (ec91734_2864_1_2269 P u) (ec91734_2864_1_2270 P u) (ec91734_2864_1_2275 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_2264 P u) (ec91734_2864_1_2273 P u) (ec91734_2864_1_2268 P u) ec91734_2864_1_401 ec91734_2864_1_315 (ec91734_2864_1_2271 P u ec91734_2864_1_21 (ec91734_2864_1_2273 P u) (ec91734_2864_1_2277 P u) (ec91734_2864_1_2274 P u)) (ec91734_2864_1_2271 P u (nat_lit 1) (ec91734_2864_1_2268 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_2272 P u))) (ec91734_2864_1_1496 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_2264 P u) (ec91734_2864_1_2273 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_433 (nat_lit 0) (ec91734_2864_1_2266 P u ec91734_2864_1_21 (ec91734_2864_1_2273 P u) (ec91734_2864_1_2277 P u) (ec91734_2864_1_2274 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_2264 P u)) h_2)))))))))) (@Eq.refl.{1} Bool Bool.true)) fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_2258 P u)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2958924) ec91734_2864_1_704 (ec91734_2864_1_1616 P) (Nat.add ec91734_2864_1_1707 ec91734_2864_1_1693) (ec91734_2864_1_2164 P (ec91734_2864_1_2091 P (ec91734_2864_1_1633 P ec91734_2864_1_1290 ec91734_2864_1_1514 Bool.false Bool.false (ec91734_2864_1_1632 P ec91734_2864_1_1281 Bool.false (nat_lit 14591) (ec91734_2864_1_1630 P ec91734_2864_1_792 (ec91734_2864_1_165 P) ec91734_2864_1_906 ec91734_2864_1_933 (ec91734_2864_1_1624 P ec91734_2864_1_326 ec91734_2864_1_792 (ec91734_2864_1_1354 P) (ec91734_2864_1_1821 P)) (ec91734_2864_1_1820 P) (ec91734_2864_1_1792 P))) (ec91734_2864_1_1633 P ec91734_2864_1_1326 ec91734_2864_1_1295 Bool.false Bool.false (ec91734_2864_1_1632 P ec91734_2864_1_1300 Bool.false (nat_lit 14719) (ec91734_2864_1_1630 P (ec91734_2864_1_165 P) (ec91734_2864_1_91 P) ec91734_2864_1_923 ec91734_2864_1_964 (ec91734_2864_1_1624 P ec91734_2864_1_443 (ec91734_2864_1_165 P) (ec91734_2864_1_1470 P) (ec91734_2864_1_1815 P)) (ec91734_2864_1_1623 P ec91734_2864_1_487 (ec91734_2864_1_91 P) (ec91734_2864_1_1499 P) (ec91734_2864_1_1810 P)) (ec91734_2864_1_1794 P))) (ec91734_2864_1_1632 P ec91734_2864_1_1279 Bool.false (nat_lit 63) (ec91734_2864_1_1630 P (ec91734_2864_1_693 P) (ec91734_2864_1_730 P) ec91734_2864_1_989 ec91734_2864_1_844 (ec91734_2864_1_1624 P ec91734_2864_1_582 (ec91734_2864_1_693 P) (ec91734_2864_1_1519 P) (ec91734_2864_1_1803 P)) (ec91734_2864_1_1623 P ec91734_2864_1_82 (ec91734_2864_1_730 P) ec91734_2864_1_663 (ec91734_2864_1_1832 P)) (ec91734_2864_1_139 (ec91734_2864_1_662 P) (ec91734_2864_1_683 P) ((ec91734_2864_1_558 P).1 (ec91734_2864_1_1795 P)) (ec91734_2864_1_2073 P u (ec91734_2864_1_2216 P u (ec91734_2864_1_2278 P u ec91734_2864_1_1609 ec91734_2864_1_1723 Bool.true Bool.false (ec91734_2864_1_2080 P u h (ec91734_2864_1_2278 P u ec91734_2864_1_1336 ec91734_2864_1_1401 Bool.true Bool.true (ec91734_2864_1_2281 P u ec91734_2864_1_1321 Bool.true (nat_lit 99) (ec91734_2864_1_2139 P u (ec91734_2864_1_2262 P u h h_1))) (ec91734_2864_1_2198 P u))) (ec91734_2864_1_2239 P u h (ec91734_2864_1_2278 P u ec91734_2864_1_1501 ec91734_2864_1_1484 Bool.false Bool.false (ec91734_2864_1_2281 P u ec91734_2864_1_1494 Bool.false (nat_lit 99) (ec91734_2864_1_2148 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91734_2864_1_144 P) (ec91734_2864_1_1464 P u)).2.2.2.2.2.2.2.2.2.2.1 h_2))) (ec91734_2864_1_2281 P u ec91734_2864_1_1474 Bool.false (nat_lit 99) (ec91734_2864_1_2160 P u (ec91734_2864_1_80 (nat_lit 1) (ec91734_2864_1_2279 P u) (ec91734_2864_1_2286 P u) (ec91734_2864_1_2263 P u h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u) (Nat.add ec91734_2864_1_1107 ec91734_2864_1_1323) (ec91734_2864_1_2279 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec91734_2864_1_2286 P u)) ec91734_2864_1_622 (Nat.mul (nat_lit 2) ec91734_2864_1_532) (ec91734_2864_1_2284 P u) (ec91734_2864_1_1659 P u (ec91734_2864_1_2286 P u) ec91734_2864_1_532 (nat_lit 2) (ec91734_2864_1_2285 P u ec91734_2864_1_13 (ec91734_2864_1_2286 P u) (ec91734_2864_1_467 P u) (ec91734_2864_1_1800 P u))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec91734_2864_1_2280 P u ec91734_2864_1_1107 ec91734_2864_1_1323 Bool.true Bool.true (ec91734_2864_1_2280 P u ec91734_2864_1_894 ec91734_2864_1_605 Bool.true Bool.true (ec91734_2864_1_2283 P u (ec91734_2864_1_2282 P u) (ec91734_2864_1_2279 P u) ec91734_2864_1_571 ec91734_2864_1_622 (ec91734_2864_1_2285 P u ec91734_2864_1_88 (ec91734_2864_1_2282 P u) (ec91734_2864_1_1510 P u) (ec91734_2864_1_1784 P u)) (ec91734_2864_1_2284 P u) (ec91734_2864_1_2261 P u h_1)) (ec91734_2864_1_1658 P u ec91734_2864_1_515 Bool.true (nat_lit 1) (ec91734_2864_1_2283 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_2252 P u) (nat_lit 0) ec91734_2864_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1653 P u)) (ec91734_2864_1_1809 P u) (ec91734_2864_1_978 P u)))) (ec91734_2864_1_2223 P u h)))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma budget :
    wordLength P.s *
      (strip P.s u + (delta P + costBound P u ^ 4 + delta P) + strip P.s u)
      + strip P.s u ≤ costBound P u ^ 2 := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u)) (ec91734_2864_1_2287 P u h))

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expansion by elementary transports

Write each mask of the larger box as a word of elementary shifts and
apply them to the smaller box. The encoded lists admit simultaneous
transport in both directions with the required congruences.

Each step has its own index set representing the two box distributions.
We compose steps on the product of the index sets, matching the neighboring
lists exactly. The size remains polynomial in `q`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L u v : ℝ}

variable (b : Pad C L)

section Word

variable (hu : Range P u) (A : SamplingPattern C (costBound P u))
include hu

local notation "price" => delta P + costBound P u ^ 4 + delta P
local notation "boundary" => strip P.s u
local notation "letterFee" => boundary + price + boundary

/-- Traverse one letter. Insert the node offsets via a match, apply
folded moves in blocks, and remove the offsets via another match. -/
lemma letter_p1
    (i : Fin P.s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * u))
    (x y : Box P.s u → Mask P)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (A.node j)) boundary)
    (hy : ∀ j, Match y (fun g => y g * simple i (A.node j)) boundary) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => x gj.1) (fun gj => y gj.1)
      letterFee := by
  let shift (z : Box P.s u → Mask P) (gj : Box P.s u × A.J) :=
    z gj.1 * simple i (A.node gj.2)

  have into : FoldableTransport C b.enc (fun gj => x gj.1) (shift x) boundary :=
    .batch_right (fun j => .of_match (hx j))
  have along : FoldableTransport C b.enc (shift x) (shift y) price := by
    apply FoldableTransport.batch
    intro g
    simp only [shift, hxy]
    exact b.move A i (x g) t (ht.trans hu.shift)
  have out : FoldableTransport C b.enc (shift y) (fun gj => y gj.1) boundary :=
    .batch_right (fun j => .of_match (hy j).symm)
  exact (into.trans along).trans out

variable (hv : v = (1 + 1 / (8 * P.s)) * u)
include hv

/-- Follow a word reaching one large-box mask. -/
lemma word_p1 (w : Box P.s v) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => gj.1.val)
      (fun gj => gj.1.val * w.val) (wordLength P.s * letterFee) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxTheorems.exists_word (s_min P) hu.large hv w
  rw [← hend]
  generalize wordLength P.s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul]
    exact .refl
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ih.trans ?_
    exact letter_p1 b hu A i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ ((A.small j).trans hu.offsets))
      (fun j => stable (k+1) i _ ((A.small j).trans hu.offsets))

end Word

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec86419_1889_1_40 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec86419_1889_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_42

@[reducible] noncomputable def ec86419_1889_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_42

@[reducible] noncomputable def ec86419_1889_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_53

@[reducible] noncomputable def ec86419_1889_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_53

@[reducible] noncomputable def ec86419_1889_1_61 :
    Nat :=
  ec86419_1889_1_60 (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_63 :
    Nat :=
  ec86419_1889_1_59 (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_64 :
    Nat :=
  ec86419_1889_1_54 (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_74 :
    Nat :=
  ec86419_1889_1_54 ec86419_1889_1_17

@[reducible] noncomputable def ec86419_1889_1_75 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec86419_1889_1_63

@[reducible] noncomputable def ec86419_1889_1_76 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_1889_1_61

@[reducible] noncomputable def ec86419_1889_1_78 :
    Nat :=
  ec86419_1889_1_58 ec86419_1889_1_17

@[reducible] noncomputable def ec86419_1889_1_79 :
    Nat :=
  ec86419_1889_1_60 ec86419_1889_1_9

@[reducible] noncomputable def ec86419_1889_1_83 :
    Nat :=
  Nat.mul (nat_lit 10) ec86419_1889_1_78

@[reducible] noncomputable def ec86419_1889_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_1889_1_74

@[reducible] noncomputable def ec86419_1889_1_89 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec86419_1889_1_76

@[reducible] noncomputable def ec86419_1889_1_103 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec86419_1889_1_85

@[reducible] noncomputable def ec86419_1889_1_114 :
    Nat :=
  Nat.add ec86419_1889_1_83 ec86419_1889_1_64

@[reducible] noncomputable def ec86419_1889_1_115 :
    Nat :=
  Nat.add ec86419_1889_1_75 ec86419_1889_1_79

theorem ec86419_1889_1_120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec86419_1889_1_118 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec86419_1889_1_118 P))) (ec86419_1889_1_118 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec86419_1889_1_118 P)

theorem ec86419_1889_1_125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec86419_1889_1_118 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_1889_1_120 P).1

theorem ec86419_1889_1_137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec86419_1889_1_112 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec86419_1889_1_112 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec86419_1889_1_139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec86419_1889_1_128) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec86419_1889_1_128 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec86419_1889_1_148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec86419_1889_1_146 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec86419_1889_1_146 P))) (ec86419_1889_1_146 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec86419_1889_1_146 P)

theorem ec86419_1889_1_153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_141 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_52 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_141 P) → @LT.lt.{0} Real Real.instLT (ec86419_1889_1_52 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec86419_1889_1_141 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_52 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec86419_1889_1_141 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec86419_1889_1_52 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_141 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_52 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_141 P) → @LE.le.{0} Real Real.instLE (ec86419_1889_1_52 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_141 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_52 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_141 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec86419_1889_1_52 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_141 P) → @LE.le.{0} Real Real.instLE (ec86419_1889_1_141 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_52 P) → @LE.le.{0} Real Real.instLE (ec86419_1889_1_52 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_141 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_52 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_141 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_52 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)

theorem ec86419_1889_1_155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_149 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_149 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec86419_1889_1_149 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec86419_1889_1_149 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_149 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_149 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_149 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_149 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec86419_1889_1_149 P) → @LE.le.{0} Real Real.instLE (ec86419_1889_1_149 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_149 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_149 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec86419_1889_1_174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P) ec86419_1889_1_42 (ec86419_1889_1_163 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P)

theorem ec86419_1889_1_176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_42 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P)

theorem ec86419_1889_1_177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_42 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P)

theorem ec86419_1889_1_178 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165

theorem ec86419_1889_1_179 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165

theorem ec86419_1889_1_180 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165 ec86419_1889_1_53 ec86419_1889_1_165 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165

theorem ec86419_1889_1_182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_1889_1_123 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_125 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.digit_lower_bound P)

@[reducible] noncomputable def ec86419_1889_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183

@[reducible] noncomputable def ec86419_1889_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183

@[reducible] noncomputable def ec86419_1889_1_186 :
    Nat :=
  ec86419_1889_1_185 (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_187 :
    Nat :=
  ec86419_1889_1_184 (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_188 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_3

@[reducible] noncomputable def ec86419_1889_1_189 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_3

@[reducible] noncomputable def ec86419_1889_1_191 :
    Nat :=
  Nat.mul (nat_lit 69) ec86419_1889_1_188

@[reducible] noncomputable def ec86419_1889_1_193 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_47

@[reducible] noncomputable def ec86419_1889_1_194 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_47

@[reducible] noncomputable def ec86419_1889_1_195 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_1889_1_189

@[reducible] noncomputable def ec86419_1889_1_196 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec86419_1889_1_189

@[reducible] noncomputable def ec86419_1889_1_199 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_69

@[reducible] noncomputable def ec86419_1889_1_200 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_69

@[reducible] noncomputable def ec86419_1889_1_202 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 417521562357619378815)) ec86419_1889_1_195

@[reducible] noncomputable def ec86419_1889_1_203 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_1889_1_199

@[reducible] noncomputable def ec86419_1889_1_204 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_80

@[reducible] noncomputable def ec86419_1889_1_205 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_80

@[reducible] noncomputable def ec86419_1889_1_206 :
    Nat :=
  Nat.mul (nat_lit 1) ec86419_1889_1_199

@[reducible] noncomputable def ec86419_1889_1_208 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_86

@[reducible] noncomputable def ec86419_1889_1_209 :
    Nat :=
  Nat.mul (nat_lit 6) ec86419_1889_1_204

@[reducible] noncomputable def ec86419_1889_1_210 :
    Nat :=
  Nat.mul (nat_lit 256) ec86419_1889_1_205

@[reducible] noncomputable def ec86419_1889_1_211 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_86

@[reducible] noncomputable def ec86419_1889_1_212 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_101

@[reducible] noncomputable def ec86419_1889_1_213 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_1889_1_211

@[reducible] noncomputable def ec86419_1889_1_214 :
    Nat :=
  Nat.mul (nat_lit 594) ec86419_1889_1_208

@[reducible] noncomputable def ec86419_1889_1_215 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_101

@[reducible] noncomputable def ec86419_1889_1_216 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_104

@[reducible] noncomputable def ec86419_1889_1_218 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_104

theorem ec86419_1889_1_219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec86419_1889_1_140 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec86419_1889_1_140 P)).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.2

@[reducible] noncomputable def ec86419_1889_1_220 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_107

@[reducible] noncomputable def ec86419_1889_1_221 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_107

@[reducible] noncomputable def ec86419_1889_1_222 :
    Nat :=
  Nat.mul (nat_lit 387) ec86419_1889_1_221

@[reducible] noncomputable def ec86419_1889_1_223 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_111

@[reducible] noncomputable def ec86419_1889_1_224 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_111

@[reducible] noncomputable def ec86419_1889_1_226 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_124

@[reducible] noncomputable def ec86419_1889_1_227 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_124

@[reducible] noncomputable def ec86419_1889_1_231 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_129

@[reducible] noncomputable def ec86419_1889_1_232 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_129

@[reducible] noncomputable def ec86419_1889_1_233 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_132

@[reducible] noncomputable def ec86419_1889_1_234 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_132

@[reducible] noncomputable def ec86419_1889_1_235 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_136

@[reducible] noncomputable def ec86419_1889_1_236 :
    Nat :=
  Nat.mul (nat_lit 280) ec86419_1889_1_233

@[reducible] noncomputable def ec86419_1889_1_237 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_136

@[reducible] noncomputable def ec86419_1889_1_238 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_144

@[reducible] noncomputable def ec86419_1889_1_239 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_144

@[reducible] noncomputable def ec86419_1889_1_244 :
    Nat :=
  Nat.mul (nat_lit 65536) ec86419_1889_1_239

@[reducible] noncomputable def ec86419_1889_1_245 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_147

@[reducible] noncomputable def ec86419_1889_1_246 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_147

@[reducible] noncomputable def ec86419_1889_1_250 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_150

@[reducible] noncomputable def ec86419_1889_1_251 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_150

@[reducible] noncomputable def ec86419_1889_1_252 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_154

@[reducible] noncomputable def ec86419_1889_1_253 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_154

@[reducible] noncomputable def ec86419_1889_1_255 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_156

@[reducible] noncomputable def ec86419_1889_1_256 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_156

@[reducible] noncomputable def ec86419_1889_1_257 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_159

@[reducible] noncomputable def ec86419_1889_1_258 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_159

@[reducible] noncomputable def ec86419_1889_1_259 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_164

@[reducible] noncomputable def ec86419_1889_1_260 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_164

@[reducible] noncomputable def ec86419_1889_1_261 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_171

@[reducible] noncomputable def ec86419_1889_1_262 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_171

@[reducible] noncomputable def ec86419_1889_1_263 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_172

@[reducible] noncomputable def ec86419_1889_1_264 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_172

@[reducible] noncomputable def ec86419_1889_1_265 :
    Nat :=
  ec86419_1889_1_185 ec86419_1889_1_175

@[reducible] noncomputable def ec86419_1889_1_266 :
    Nat :=
  Nat.mul (nat_lit 65536) ec86419_1889_1_264

@[reducible] noncomputable def ec86419_1889_1_267 :
    Nat :=
  ec86419_1889_1_184 ec86419_1889_1_175

@[reducible] noncomputable def ec86419_1889_1_269 :
    Nat :=
  Nat.mul (nat_lit 65536) ec86419_1889_1_267

@[reducible] noncomputable def ec86419_1889_1_273 :
    Nat :=
  Nat.add ec86419_1889_1_208 ec86419_1889_1_200

@[reducible] noncomputable def ec86419_1889_1_274 :
    Nat :=
  Nat.add ec86419_1889_1_206 ec86419_1889_1_204

@[reducible] noncomputable def ec86419_1889_1_275 :
    Nat :=
  Nat.add ec86419_1889_1_191 ec86419_1889_1_213

@[reducible] noncomputable def ec86419_1889_1_277 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 183003763642655113215)) ec86419_1889_1_273

@[reducible] noncomputable def ec86419_1889_1_278 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6076296839697533055)) ec86419_1889_1_275

@[reducible] noncomputable def ec86419_1889_1_279 :
    Nat :=
  Nat.add ec86419_1889_1_223 ec86419_1889_1_196

@[reducible] noncomputable def ec86419_1889_1_280 :
    Nat :=
  Nat.add ec86419_1889_1_194 ec86419_1889_1_222

@[reducible] noncomputable def ec86419_1889_1_281 :
    Nat :=
  Nat.add ec86419_1889_1_214 ec86419_1889_1_210

@[reducible] noncomputable def ec86419_1889_1_282 :
    Nat :=
  Nat.add ec86419_1889_1_226 ec86419_1889_1_196

@[reducible] noncomputable def ec86419_1889_1_283 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 714858451729121535)) ec86419_1889_1_281

@[reducible] noncomputable def ec86419_1889_1_284 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_280

@[reducible] noncomputable def ec86419_1889_1_285 :
    Nat :=
  Nat.add ec86419_1889_1_215 ec86419_1889_1_218

@[reducible] noncomputable def ec86419_1889_1_286 :
    Nat :=
  ec86419_1889_1_15 ec86419_1889_1_285

theorem ec86419_1889_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P) ec86419_1889_1_17 (ec86419_1889_1_151 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P) ec86419_1889_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec86419_1889_1_151 P) (ec86419_1889_1_174 P)

theorem ec86419_1889_1_288 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165 ec86419_1889_1_9 ec86419_1889_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165 ec86419_1889_1_9 ec86419_1889_1_133 ec86419_1889_1_84 ec86419_1889_1_180

@[reducible] noncomputable def ec86419_1889_1_289 :
    Nat :=
  Nat.add ec86419_1889_1_232 ec86419_1889_1_212

@[reducible] noncomputable def ec86419_1889_1_290 :
    Nat :=
  Nat.add ec86419_1889_1_246 ec86419_1889_1_196

@[reducible] noncomputable def ec86419_1889_1_291 :
    Nat :=
  Nat.add ec86419_1889_1_203 ec86419_1889_1_237

@[reducible] noncomputable def ec86419_1889_1_294 :
    Nat :=
  Nat.add ec86419_1889_1_227 ec86419_1889_1_220

@[reducible] noncomputable def ec86419_1889_1_295 :
    Nat :=
  Nat.add ec86419_1889_1_209 ec86419_1889_1_235

@[reducible] noncomputable def ec86419_1889_1_297 :
    Nat :=
  ec86419_1889_1_15 ec86419_1889_1_289

@[reducible] noncomputable def ec86419_1889_1_299 :
    Nat :=
  Nat.add ec86419_1889_1_224 ec86419_1889_1_226

@[reducible] noncomputable def ec86419_1889_1_300 :
    Nat :=
  Nat.add ec86419_1889_1_216 ec86419_1889_1_234

@[reducible] noncomputable def ec86419_1889_1_301 :
    Nat :=
  ec86419_1889_1_15 ec86419_1889_1_295

@[reducible] noncomputable def ec86419_1889_1_302 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25362431)) ec86419_1889_1_294

@[reducible] noncomputable def ec86419_1889_1_305 :
    Nat :=
  ec86419_1889_1_15 ec86419_1889_1_300

@[reducible] noncomputable def ec86419_1889_1_306 :
    Nat :=
  ec86419_1889_1_0 ec86419_1889_1_299

@[reducible] noncomputable def ec86419_1889_1_307 :
    Nat :=
  Nat.add ec86419_1889_1_261 ec86419_1889_1_187

@[reducible] noncomputable def ec86419_1889_1_308 :
    Nat :=
  Nat.add ec86419_1889_1_259 ec86419_1889_1_193

@[reducible] noncomputable def ec86419_1889_1_309 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_308

@[reducible] noncomputable def ec86419_1889_1_310 :
    Nat :=
  Nat.add ec86419_1889_1_245 ec86419_1889_1_238

@[reducible] noncomputable def ec86419_1889_1_312 :
    Nat :=
  ec86419_1889_1_16 ec86419_1889_1_310

@[reducible] noncomputable def ec86419_1889_1_313 :
    Nat :=
  Nat.add ec86419_1889_1_274 ec86419_1889_1_186

@[reducible] noncomputable def ec86419_1889_1_314 :
    Nat :=
  Nat.add ec86419_1889_1_251 ec86419_1889_1_258

@[reducible] noncomputable def ec86419_1889_1_315 :
    Nat :=
  Nat.add ec86419_1889_1_252 ec86419_1889_1_256

@[reducible] noncomputable def ec86419_1889_1_316 :
    Nat :=
  Nat.add ec86419_1889_1_236 ec86419_1889_1_263

@[reducible] noncomputable def ec86419_1889_1_317 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_313

@[reducible] noncomputable def ec86419_1889_1_318 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_314

@[reducible] noncomputable def ec86419_1889_1_319 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 108930811692056575)) ec86419_1889_1_316

@[reducible] noncomputable def ec86419_1889_1_320 :
    Nat :=
  Nat.add ec86419_1889_1_202 ec86419_1889_1_278

@[reducible] noncomputable def ec86419_1889_1_321 :
    Nat :=
  Nat.add ec86419_1889_1_265 ec86419_1889_1_255

@[reducible] noncomputable def ec86419_1889_1_322 :
    Nat :=
  Nat.add ec86419_1889_1_260 ec86419_1889_1_262

@[reducible] noncomputable def ec86419_1889_1_324 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_321

@[reducible] noncomputable def ec86419_1889_1_325 :
    Nat :=
  Nat.add ec86419_1889_1_244 ec86419_1889_1_279

@[reducible] noncomputable def ec86419_1889_1_327 :
    Nat :=
  ec86419_1889_1_0 ec86419_1889_1_325

@[reducible] noncomputable def ec86419_1889_1_328 :
    Nat :=
  Nat.add ec86419_1889_1_291 ec86419_1889_1_231

@[reducible] noncomputable def ec86419_1889_1_329 :
    Nat :=
  ec86419_1889_1_15 ec86419_1889_1_328

@[reducible] noncomputable def ec86419_1889_1_330 :
    Nat :=
  Nat.add ec86419_1889_1_269 ec86419_1889_1_282

@[reducible] noncomputable def ec86419_1889_1_331 :
    Nat :=
  Nat.add ec86419_1889_1_307 ec86419_1889_1_253

@[reducible] noncomputable def ec86419_1889_1_332 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_331

@[reducible] noncomputable def ec86419_1889_1_333 :
    Nat :=
  Nat.add ec86419_1889_1_266 ec86419_1889_1_290

@[reducible] noncomputable def ec86419_1889_1_334 :
    Nat :=
  ec86419_1889_1_16 ec86419_1889_1_333

@[reducible] noncomputable def ec86419_1889_1_336 :
    Nat :=
  Nat.add ec86419_1889_1_284 ec86419_1889_1_277

@[reducible] noncomputable def ec86419_1889_1_337 :
    Nat :=
  Nat.add ec86419_1889_1_315 ec86419_1889_1_250

@[reducible] noncomputable def ec86419_1889_1_338 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_337

@[reducible] noncomputable def ec86419_1889_1_340 :
    Nat :=
  Nat.add ec86419_1889_1_257 ec86419_1889_1_322

@[reducible] noncomputable def ec86419_1889_1_341 :
    Nat :=
  ec86419_1889_1_8 ec86419_1889_1_340

@[reducible] noncomputable def ec86419_1889_1_343 :
    Nat :=
  Nat.add ec86419_1889_1_302 ec86419_1889_1_312

@[reducible] noncomputable def ec86419_1889_1_345 :
    Nat :=
  Nat.add ec86419_1889_1_324 ec86419_1889_1_309

@[reducible] noncomputable def ec86419_1889_1_346 :
    Nat :=
  Nat.add ec86419_1889_1_286 ec86419_1889_1_327

@[reducible] noncomputable def ec86419_1889_1_347 :
    Nat :=
  Nat.add ec86419_1889_1_297 ec86419_1889_1_329

@[reducible] noncomputable def ec86419_1889_1_348 :
    Nat :=
  Nat.add ec86419_1889_1_318 ec86419_1889_1_320

@[reducible] noncomputable def ec86419_1889_1_350 :
    Nat :=
  Nat.add ec86419_1889_1_305 ec86419_1889_1_332

@[reducible] noncomputable def ec86419_1889_1_352 :
    Nat :=
  Nat.add ec86419_1889_1_317 ec86419_1889_1_336

@[reducible] noncomputable def ec86419_1889_1_353 :
    Nat :=
  Nat.add ec86419_1889_1_306 ec86419_1889_1_343

@[reducible] noncomputable def ec86419_1889_1_355 :
    Nat :=
  Nat.add ec86419_1889_1_283 ec86419_1889_1_347

@[reducible] noncomputable def ec86419_1889_1_356 :
    Nat :=
  Nat.add ec86419_1889_1_301 ec86419_1889_1_346

@[reducible] noncomputable def ec86419_1889_1_357 :
    Nat :=
  Nat.add ec86419_1889_1_319 ec86419_1889_1_345

@[reducible] noncomputable def ec86419_1889_1_358 :
    Nat :=
  Nat.add ec86419_1889_1_338 ec86419_1889_1_341

@[reducible] noncomputable def ec86419_1889_1_360 :
    Nat :=
  Nat.add ec86419_1889_1_334 ec86419_1889_1_350

@[reducible] noncomputable def ec86419_1889_1_366 :
    Nat :=
  Nat.add ec86419_1889_1_330 ec86419_1889_1_358

@[reducible] noncomputable def ec86419_1889_1_367 :
    Nat :=
  Nat.add ec86419_1889_1_348 ec86419_1889_1_353

@[reducible] noncomputable def ec86419_1889_1_370 :
    Nat :=
  Nat.add ec86419_1889_1_357 ec86419_1889_1_352

@[reducible] noncomputable def ec86419_1889_1_372 :
    Nat :=
  Nat.add ec86419_1889_1_355 ec86419_1889_1_356

theorem ec86419_1889_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)

theorem ec86419_1889_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_183 (ec86419_1889_1_373 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)

theorem ec86419_1889_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)

theorem ec86419_1889_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)

theorem ec86419_1889_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_1889_1_375 P)

theorem ec86419_1889_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_1889_1_375 P)

theorem ec86419_1889_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec86419_1889_1_375 P)

theorem ec86419_1889_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_1889_1_375 P)

theorem ec86419_1889_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_1889_1_375 P)

theorem ec86419_1889_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_1889_1_375 P)

theorem ec86419_1889_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_1889_1_375 P)

theorem ec86419_1889_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_1889_1_375 P)

theorem ec86419_1889_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_1889_1_375 P)

theorem ec86419_1889_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_1889_1_375 P)

theorem ec86419_1889_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_34) ec86419_1889_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec86419_1889_1_34)) (Nat.mul n ec86419_1889_1_199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_385 P ec86419_1889_1_34 ec86419_1889_1_199

theorem ec86419_1889_1_390 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_1889_1_133 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165 (Nat.add ec86419_1889_1_89 ec86419_1889_1_115) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_1889_1_133 (nat_lit 0) (ec86419_1889_1_59 ec86419_1889_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec86419_1889_1_181) (ec86419_1889_1_179 ec86419_1889_1_9 ec86419_1889_1_133 ec86419_1889_1_84 ec86419_1889_1_180) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_1889_1_181 ec86419_1889_1_89 ec86419_1889_1_115 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_1889_1_181 ec86419_1889_1_76 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_1889_1_181 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_1889_1_57 (nat_lit 0) ec86419_1889_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec86419_1889_1_181) (ec86419_1889_1_178 (nat_lit 1) ec86419_1889_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec86419_1889_1_288) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec86419_1889_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec86419_1889_1_57) ec86419_1889_1_133 ec86419_1889_1_75 ec86419_1889_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_1889_1_181 ec86419_1889_1_57 ec86419_1889_1_63 (nat_lit 1000000) (ec86419_1889_1_179 (nat_lit 1) ec86419_1889_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec86419_1889_1_288)) (ec86419_1889_1_178 ec86419_1889_1_9 ec86419_1889_1_133 ec86419_1889_1_84 ec86419_1889_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec86419_1889_1_133 ec86419_1889_1_57 Bool.false (nat_lit 1000000) (nat_lit 0) ec86419_1889_1_131)))

@[reducible] noncomputable def ec86419_1889_1_391 :
    Nat :=
  Nat.add ec86419_1889_1_360 ec86419_1889_1_366

theorem ec86419_1889_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_1889_1_153 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P) (Nat.add ec86419_1889_1_103 ec86419_1889_1_114) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_1889_1_141 P) (nat_lit 0) (ec86419_1889_1_58 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec86419_1889_1_173 P)) (ec86419_1889_1_176 P (nat_lit 1) (ec86419_1889_1_141 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec86419_1889_1_287 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_1889_1_173 P) ec86419_1889_1_103 ec86419_1889_1_114 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_1889_1_173 P) ec86419_1889_1_85 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_1889_1_173 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (nat_lit 0) ec86419_1889_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_1889_1_173 P)) (ec86419_1889_1_177 P ec86419_1889_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec86419_1889_1_151 P) (ec86419_1889_1_174 P)) (ec86419_1889_1_219 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_1889_1_173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec86419_1889_1_141 P) ec86419_1889_1_83 ec86419_1889_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_1889_1_173 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_78 (nat_lit 10) (ec86419_1889_1_176 P ec86419_1889_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec86419_1889_1_151 P) (ec86419_1889_1_174 P))) (ec86419_1889_1_177 P (nat_lit 1) (ec86419_1889_1_141 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec86419_1889_1_287 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec86419_1889_1_141 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 10) (nat_lit 0) (ec86419_1889_1_137 P))))) ((ec86419_1889_1_40 P).2.1 (ec86419_1889_1_182 P))

@[reducible] noncomputable def ec86419_1889_1_393 :
    Nat :=
  Nat.add ec86419_1889_1_367 ec86419_1889_1_370

@[reducible] noncomputable def ec86419_1889_1_395 :
    Nat :=
  Nat.add ec86419_1889_1_372 ec86419_1889_1_391

theorem ec86419_1889_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_175 (ec86419_1889_1_371 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_175 (ec86419_1889_1_37 P) (ec86419_1889_1_371 P) (ec86419_1889_1_376 P)

theorem ec86419_1889_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_172 (ec86419_1889_1_369 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_172 (ec86419_1889_1_126 P) (ec86419_1889_1_369 P) (ec86419_1889_1_396 P)

theorem ec86419_1889_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_171 (ec86419_1889_1_368 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_171 (ec86419_1889_1_33 P) (ec86419_1889_1_368 P) (ec86419_1889_1_397 P)

theorem ec86419_1889_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_164 (ec86419_1889_1_363 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_164 (ec86419_1889_1_152 P) (ec86419_1889_1_363 P) (ec86419_1889_1_398 P)

theorem ec86419_1889_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_146 P) ec86419_1889_1_193 → @Eq.{1} Real (ec86419_1889_1_152 P) (ec86419_1889_1_146 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_259 ec86419_1889_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_388 P (ec86419_1889_1_152 P) (ec86419_1889_1_146 P) ec86419_1889_1_259 ec86419_1889_1_193 (ec86419_1889_1_374 P ec86419_1889_1_164 (ec86419_1889_1_152 P) (ec86419_1889_1_363 P) (ec86419_1889_1_398 P))

theorem ec86419_1889_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_33 P) ec86419_1889_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_152 P) (ec86419_1889_1_33 P)) (Nat.add ec86419_1889_1_260 ec86419_1889_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_380 P (ec86419_1889_1_152 P) (ec86419_1889_1_33 P) ec86419_1889_1_260 ec86419_1889_1_262 (ec86419_1889_1_378 P ec86419_1889_1_164 (ec86419_1889_1_152 P) (ec86419_1889_1_363 P) (ec86419_1889_1_398 P))

theorem ec86419_1889_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_168 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_159 (ec86419_1889_1_168 P) (ec86419_1889_1_362 P) (ec86419_1889_1_399 P)

theorem ec86419_1889_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_168 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_159 (ec86419_1889_1_168 P) (ec86419_1889_1_362 P) (ec86419_1889_1_399 P)

theorem ec86419_1889_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_159 (ec86419_1889_1_362 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_159 (ec86419_1889_1_168 P) (ec86419_1889_1_362 P) (ec86419_1889_1_399 P)

theorem ec86419_1889_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_152 P) (ec86419_1889_1_33 P)) ec86419_1889_1_322 → @Eq.{1} Real (ec86419_1889_1_168 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_152 P) (ec86419_1889_1_33 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_257 ec86419_1889_1_322) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_388 P (ec86419_1889_1_168 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_152 P) (ec86419_1889_1_33 P)) ec86419_1889_1_257 ec86419_1889_1_322 (ec86419_1889_1_403 P)

theorem ec86419_1889_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_67 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_156 (ec86419_1889_1_67 P) (ec86419_1889_1_361 P) (ec86419_1889_1_404 P)

theorem ec86419_1889_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_67 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_156 (ec86419_1889_1_67 P) (ec86419_1889_1_361 P) (ec86419_1889_1_404 P)

theorem ec86419_1889_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_156 (ec86419_1889_1_361 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_156 (ec86419_1889_1_67 P) (ec86419_1889_1_361 P) (ec86419_1889_1_404 P)

theorem ec86419_1889_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_154 (ec86419_1889_1_359 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_154 (ec86419_1889_1_145 P) (ec86419_1889_1_359 P) (ec86419_1889_1_408 P)

theorem ec86419_1889_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_145 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_154 (ec86419_1889_1_145 P) (ec86419_1889_1_359 P) (ec86419_1889_1_408 P)

theorem ec86419_1889_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_67 P)) ec86419_1889_1_256 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_145 P) (ec86419_1889_1_67 P))) (Nat.add ec86419_1889_1_252 ec86419_1889_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_381 P (ec86419_1889_1_145 P) (ec86419_1889_1_67 P) ec86419_1889_1_252 ec86419_1889_1_256 (ec86419_1889_1_411 P)

theorem ec86419_1889_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_150 (ec86419_1889_1_354 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_150 (ec86419_1889_1_167 P) (ec86419_1889_1_354 P) (ec86419_1889_1_409 P)

theorem ec86419_1889_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_167 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_150 (ec86419_1889_1_167 P) (ec86419_1889_1_354 P) (ec86419_1889_1_409 P)

theorem ec86419_1889_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_167 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_150 (ec86419_1889_1_167 P) (ec86419_1889_1_354 P) (ec86419_1889_1_409 P)

theorem ec86419_1889_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_168 P) ec86419_1889_1_258 → @LT.lt.{0} Real Real.instLT (ec86419_1889_1_167 P) (ec86419_1889_1_168 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_251 ec86419_1889_1_258) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_384 P (ec86419_1889_1_167 P) (ec86419_1889_1_168 P) ec86419_1889_1_251 ec86419_1889_1_258 (ec86419_1889_1_414 P)

theorem ec86419_1889_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_152 P) (ec86419_1889_1_33 P)) (Nat.add ec86419_1889_1_260 ec86419_1889_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_401 P (ec86419_1889_1_378 P ec86419_1889_1_171 (ec86419_1889_1_33 P) (ec86419_1889_1_368 P) (ec86419_1889_1_397 P))

theorem ec86419_1889_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_118 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_147 (ec86419_1889_1_118 P) (ec86419_1889_1_351 P) (ec86419_1889_1_413 P)

theorem ec86419_1889_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_147 (ec86419_1889_1_351 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_147 (ec86419_1889_1_118 P) (ec86419_1889_1_351 P) (ec86419_1889_1_413 P)

theorem ec86419_1889_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_118 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_147 (ec86419_1889_1_118 P) (ec86419_1889_1_351 P) (ec86419_1889_1_413 P)

theorem ec86419_1889_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_67 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_37 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_265 ec86419_1889_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_37 P)) (ec86419_1889_1_67 P) ec86419_1889_1_265 ec86419_1889_1_255 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_1889_1_375 P) (ec86419_1889_1_37 P) ec86419_1889_1_265 (ec86419_1889_1_378 P ec86419_1889_1_175 (ec86419_1889_1_37 P) (ec86419_1889_1_371 P) (ec86419_1889_1_376 P))) (ec86419_1889_1_407 P)

theorem ec86419_1889_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_265 ec86419_1889_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_423 P (ec86419_1889_1_40 P).1

theorem ec86419_1889_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_72 ec86419_1889_1_196 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_118 P) ec86419_1889_1_72) (Nat.add ec86419_1889_1_246 ec86419_1889_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_380 P (ec86419_1889_1_118 P) ec86419_1889_1_72 ec86419_1889_1_246 ec86419_1889_1_196 (ec86419_1889_1_420 P)

theorem ec86419_1889_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_130 P) ec86419_1889_1_238 → @Eq.{1} Real (ec86419_1889_1_130 P) (ec86419_1889_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_245 ec86419_1889_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (ec86419_1889_1_118 P) (ec86419_1889_1_130 P) ec86419_1889_1_245 ec86419_1889_1_238 (ec86419_1889_1_422 P)

theorem ec86419_1889_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_130 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_144 (ec86419_1889_1_130 P) (ec86419_1889_1_349 P) (ec86419_1889_1_421 P)

theorem ec86419_1889_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_144 (ec86419_1889_1_349 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_144 (ec86419_1889_1_130 P) (ec86419_1889_1_349 P) (ec86419_1889_1_421 P)

theorem ec86419_1889_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_1889_1_321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_321 Bool.false (nat_lit 65535) (ec86419_1889_1_424 P)

theorem ec86419_1889_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_136 (ec86419_1889_1_344 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_136 ec86419_1889_1_32 (ec86419_1889_1_344 P) (ec86419_1889_1_428 P)

theorem ec86419_1889_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_324 ec86419_1889_1_309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_324 ec86419_1889_1_309 Bool.false Bool.false (ec86419_1889_1_430 P)

theorem ec86419_1889_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_43 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_132 (ec86419_1889_1_43 P) (ec86419_1889_1_342 P) (ec86419_1889_1_434 P)

theorem ec86419_1889_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_43 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_132 (ec86419_1889_1_43 P) (ec86419_1889_1_342 P) (ec86419_1889_1_434 P)

theorem ec86419_1889_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_132 (ec86419_1889_1_342 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_132 (ec86419_1889_1_43 P) (ec86419_1889_1_342 P) (ec86419_1889_1_434 P)

theorem ec86419_1889_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec86419_1889_1_43 P))) (Nat.mul (nat_lit 280) ec86419_1889_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_385 P (ec86419_1889_1_43 P) ec86419_1889_1_233 (nat_lit 280) (ec86419_1889_1_438 P)

theorem ec86419_1889_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_129 (ec86419_1889_1_339 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_129 ec86419_1889_1_38 (ec86419_1889_1_339 P) (ec86419_1889_1_439 P)

theorem ec86419_1889_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_126 P) ec86419_1889_1_263 → @Eq.{1} Real (ec86419_1889_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec86419_1889_1_43 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_236 ec86419_1889_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec86419_1889_1_43 P)) (ec86419_1889_1_126 P) ec86419_1889_1_236 ec86419_1889_1_263 (ec86419_1889_1_440 P)

theorem ec86419_1889_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_124 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_335 P) (ec86419_1889_1_442 P)

theorem ec86419_1889_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_124 (ec86419_1889_1_335 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_124 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_335 P) (ec86419_1889_1_442 P)

theorem ec86419_1889_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_124 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_335 P) (ec86419_1889_1_442 P)

theorem ec86419_1889_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_72 ec86419_1889_1_196 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_72) (Nat.add ec86419_1889_1_226 ec86419_1889_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_380 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_72 ec86419_1889_1_226 ec86419_1889_1_196 (ec86419_1889_1_448 P)

theorem ec86419_1889_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec86419_1889_1_220 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_227 ec86419_1889_1_220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_382 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec86419_1889_1_227 ec86419_1889_1_220 (ec86419_1889_1_446 P)

theorem ec86419_1889_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_123 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_111 (ec86419_1889_1_123 P) (ec86419_1889_1_326 P) (ec86419_1889_1_447 P)

theorem ec86419_1889_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_111 (ec86419_1889_1_326 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_111 (ec86419_1889_1_123 P) (ec86419_1889_1_326 P) (ec86419_1889_1_447 P)

theorem ec86419_1889_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_226 → @LE.le.{0} Real Real.instLE (ec86419_1889_1_123 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_224 ec86419_1889_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_382 P (ec86419_1889_1_123 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_224 ec86419_1889_1_226 (ec86419_1889_1_452 P)

theorem ec86419_1889_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_107 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_1889_1_323 P) (ec86419_1889_1_453 P)

theorem ec86419_1889_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_107 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_1889_1_323 P) (ec86419_1889_1_453 P)

theorem ec86419_1889_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_107 (ec86419_1889_1_323 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_107 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_1889_1_323 P) (ec86419_1889_1_453 P)

theorem ec86419_1889_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_1889_1_167 P) (ec86419_1889_1_168 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_251 ec86419_1889_1_258) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_418 P (ec86419_1889_1_402 P)

theorem ec86419_1889_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_145 P) (ec86419_1889_1_67 P))) (Nat.add ec86419_1889_1_252 ec86419_1889_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_412 P (ec86419_1889_1_406 P)

theorem ec86419_1889_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 387) ec86419_1889_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_385 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec86419_1889_1_221 (nat_lit 387) (ec86419_1889_1_457 P)

theorem ec86419_1889_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_70 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_104 (ec86419_1889_1_70 P) (ec86419_1889_1_311 P) (ec86419_1889_1_458 P)

theorem ec86419_1889_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_104 (ec86419_1889_1_311 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_104 (ec86419_1889_1_70 P) (ec86419_1889_1_311 P) (ec86419_1889_1_458 P)

theorem ec86419_1889_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec86419_1889_1_43 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_236 ec86419_1889_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_444 P (ec86419_1889_1_378 P ec86419_1889_1_172 (ec86419_1889_1_126 P) (ec86419_1889_1_369 P) (ec86419_1889_1_396 P))

theorem ec86419_1889_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_236 ec86419_1889_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_465 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec86419_1889_1_28 P) ec86419_1889_1_46 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec86419_1889_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_167 P) ec86419_1889_1_250 → @Eq.{1} Real (ec86419_1889_1_167 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_145 P) (ec86419_1889_1_67 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_315 ec86419_1889_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_145 P) (ec86419_1889_1_67 P)) (ec86419_1889_1_167 P) ec86419_1889_1_315 ec86419_1889_1_250 (ec86419_1889_1_460 P)

theorem ec86419_1889_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_43 P) ec86419_1889_1_234 → @LE.le.{0} Real Real.instLE (ec86419_1889_1_70 P) (ec86419_1889_1_43 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_216 ec86419_1889_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_382 P (ec86419_1889_1_70 P) (ec86419_1889_1_43 P) ec86419_1889_1_216 ec86419_1889_1_234 (ec86419_1889_1_462 P)

theorem ec86419_1889_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_101 (ec86419_1889_1_276 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_101 ec86419_1889_1_138 (ec86419_1889_1_276 P) (ec86419_1889_1_463 P)

theorem ec86419_1889_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_168 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_152 P) (ec86419_1889_1_33 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_257 ec86419_1889_1_322) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_405 P (ec86419_1889_1_419 P)

theorem ec86419_1889_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_257 ec86419_1889_1_322) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_472 P ((ec86419_1889_1_155 P).2.2.2.2.2.2.2.2.2.2.1 ((ec86419_1889_1_155 P).1 (ec86419_1889_1_148 P).1 (ec86419_1889_1_219 P)))

theorem ec86419_1889_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 108930811692056575)) ec86419_1889_1_316) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_316 Bool.false (nat_lit 108930811692056575) (ec86419_1889_1_466 P)

theorem ec86419_1889_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_86 (ec86419_1889_1_254 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_86 ec86419_1889_1_122 (ec86419_1889_1_254 P) (ec86419_1889_1_470 P)

theorem ec86419_1889_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_86 ec86419_1889_1_122 (ec86419_1889_1_254 P) (ec86419_1889_1_470 P)

theorem ec86419_1889_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_86 ec86419_1889_1_122 (ec86419_1889_1_254 P) (ec86419_1889_1_470 P)

theorem ec86419_1889_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_1889_1_340) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_340 Bool.false (nat_lit 65535) (ec86419_1889_1_473 P)

theorem ec86419_1889_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_80 ec86419_1889_1_35 (ec86419_1889_1_225 P) (ec86419_1889_1_475 P)

theorem ec86419_1889_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_1889_1_122) (Nat.mul (nat_lit 100) ec86419_1889_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_387 P ec86419_1889_1_122 ec86419_1889_1_211 (nat_lit 100) (ec86419_1889_1_476 P)

theorem ec86419_1889_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_80 (ec86419_1889_1_225 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_80 ec86419_1889_1_35 (ec86419_1889_1_225 P) (ec86419_1889_1_475 P)

theorem ec86419_1889_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_34 ec86419_1889_1_200 → @Eq.{1} Real ec86419_1889_1_34 ec86419_1889_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_208 ec86419_1889_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P ec86419_1889_1_122 ec86419_1889_1_34 ec86419_1889_1_208 ec86419_1889_1_200 (ec86419_1889_1_477 P)

theorem ec86419_1889_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_319 ec86419_1889_1_345) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_319 ec86419_1889_1_345 Bool.false Bool.false (ec86419_1889_1_474 P)

theorem ec86419_1889_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_69 ec86419_1889_1_34 (ec86419_1889_1_201 P) (ec86419_1889_1_484 P)

theorem ec86419_1889_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_69 ec86419_1889_1_34 (ec86419_1889_1_201 P) (ec86419_1889_1_484 P)

theorem ec86419_1889_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_69 (ec86419_1889_1_201 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_69 ec86419_1889_1_34 (ec86419_1889_1_201 P) (ec86419_1889_1_484 P)

theorem ec86419_1889_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_47 ec86419_1889_1_119 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_47 (ec86419_1889_1_146 P) ec86419_1889_1_119 (ec86419_1889_1_491 P)

theorem ec86419_1889_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_146 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_47 (ec86419_1889_1_146 P) ec86419_1889_1_119 (ec86419_1889_1_491 P)

theorem ec86419_1889_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_47 (ec86419_1889_1_146 P) ec86419_1889_1_119 (ec86419_1889_1_491 P)

theorem ec86419_1889_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec86419_1889_1_34)) (Nat.mul (nat_lit 1) ec86419_1889_1_199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_389 P (nat_lit 1) (ec86419_1889_1_489 P)

theorem ec86419_1889_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) ec86419_1889_1_3 ec86419_1889_1_77 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_377 P ec86419_1889_1_3 ec86419_1889_1_57 ec86419_1889_1_77 (ec86419_1889_1_493 P)

theorem ec86419_1889_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_3 ec86419_1889_1_57 ec86419_1889_1_77 (ec86419_1889_1_493 P)

theorem ec86419_1889_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_3 ec86419_1889_1_57 ec86419_1889_1_77 (ec86419_1889_1_493 P)

theorem ec86419_1889_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_35) ec86419_1889_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_56 ec86419_1889_1_35)) (Nat.add ec86419_1889_1_206 ec86419_1889_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_381 P ec86419_1889_1_56 ec86419_1889_1_35 ec86419_1889_1_206 ec86419_1889_1_204 (ec86419_1889_1_497 P)

theorem ec86419_1889_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec86419_1889_1_222 → @Eq.{1} Real (ec86419_1889_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_194 ec86419_1889_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_388 P (ec86419_1889_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec86419_1889_1_194 ec86419_1889_1_222 (ec86419_1889_1_494 P)

theorem ec86419_1889_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P (nat_lit 1) ec86419_1889_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6182055054796583236092)) (ec86419_1889_1_499 P)

theorem ec86419_1889_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec86419_1889_1_57) (Nat.mul (nat_lit 1048576) ec86419_1889_1_189) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_387 P ec86419_1889_1_57 ec86419_1889_1_189 (nat_lit 1048576) (ec86419_1889_1_500 P)

theorem ec86419_1889_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec86419_1889_1_57)) (Nat.mul (nat_lit 69) ec86419_1889_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_385 P ec86419_1889_1_57 ec86419_1889_1_188 (nat_lit 69) (ec86419_1889_1_501 P)

theorem ec86419_1889_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_1889_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add (nat_lit 0) ec86419_1889_1_189) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_384 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_1889_1_57 (nat_lit 0) ec86419_1889_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_1889_1_375 P)) (ec86419_1889_1_500 P)

theorem ec86419_1889_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add (nat_lit 0) ec86419_1889_1_189) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_509 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec86419_1889_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_1889_1_122) ec86419_1889_1_213 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec86419_1889_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_1889_1_122) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_191 ec86419_1889_1_213) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_384 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec86419_1889_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_1889_1_122) ec86419_1889_1_191 ec86419_1889_1_213 (ec86419_1889_1_508 P)

theorem ec86419_1889_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_130 P) (ec86419_1889_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_245 ec86419_1889_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_426 P (ec86419_1889_1_427 P)

theorem ec86419_1889_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_245 ec86419_1889_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_512 P (ec86419_1889_1_120 P).2

theorem ec86419_1889_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 417521562357619378815)) ec86419_1889_1_195) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_195 Bool.true (nat_lit 417521562357619378815) (ec86419_1889_1_510 P)

theorem ec86419_1889_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 1662152278015)) ec86419_1889_1_310) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_310 Bool.false (nat_lit 1662152278015) (ec86419_1889_1_513 P)

theorem ec86419_1889_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_278 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_202 ec86419_1889_1_278) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_202 ec86419_1889_1_278 Bool.true Bool.true (ec86419_1889_1_514 P)

theorem ec86419_1889_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_152 P) (ec86419_1889_1_146 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_259 ec86419_1889_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_400 P (ec86419_1889_1_495 P)

theorem ec86419_1889_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_259 ec86419_1889_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_517 P (ec86419_1889_1_148 P).2

theorem ec86419_1889_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_167 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_145 P) (ec86419_1889_1_67 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_315 ec86419_1889_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_467 P (ec86419_1889_1_415 P)

theorem ec86419_1889_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_1889_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_308 Bool.false (nat_lit 65535) (ec86419_1889_1_518 P)

theorem ec86419_1889_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_315 ec86419_1889_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_520 P ((ec86419_1889_1_153 P).2.2.2.2.2.2.2.2.2.2.1 (ec86419_1889_1_392 P))

theorem ec86419_1889_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_1889_1_337) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_337 Bool.false (nat_lit 65535) (ec86419_1889_1_523 P)

theorem ec86419_1889_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_338 ec86419_1889_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_338 ec86419_1889_1_341 Bool.false Bool.false (ec86419_1889_1_524 P)

theorem ec86419_1889_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec86419_1889_1_123 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_224 ec86419_1889_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_455 P (ec86419_1889_1_448 P)

theorem ec86419_1889_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_224 ec86419_1889_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_527 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.digit_lower_bound P)

theorem ec86419_1889_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 25362430)) ec86419_1889_1_299) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_299 Bool.false (nat_lit 25362430) (ec86419_1889_1_528 P)

theorem ec86419_1889_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_227 ec86419_1889_1_220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_450 P (ec86419_1889_1_456 P)

theorem ec86419_1889_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_227 ec86419_1889_1_220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_531 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.K_le P)

theorem ec86419_1889_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 25362431)) ec86419_1889_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_294 Bool.false (nat_lit 25362431) (ec86419_1889_1_532 P)

theorem ec86419_1889_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_306 ec86419_1889_1_343) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_306 ec86419_1889_1_343 Bool.false Bool.false (ec86419_1889_1_530 P)

theorem ec86419_1889_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_118 P) ec86419_1889_1_72) (Nat.add ec86419_1889_1_246 ec86419_1889_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_425 P (ec86419_1889_1_507 P)

theorem ec86419_1889_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_302 ec86419_1889_1_312) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_302 ec86419_1889_1_312 Bool.false Bool.false (ec86419_1889_1_535 P)

theorem ec86419_1889_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_72) (Nat.add ec86419_1889_1_226 ec86419_1889_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_449 P (ec86419_1889_1_507 P)

theorem ec86419_1889_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_118 P) ec86419_1889_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_266 ec86419_1889_1_290) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_384 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_118 P) ec86419_1889_1_72) ec86419_1889_1_266 ec86419_1889_1_290 (ec86419_1889_1_385 P (ec86419_1889_1_126 P) ec86419_1889_1_264 (nat_lit 65536) (ec86419_1889_1_374 P ec86419_1889_1_172 (ec86419_1889_1_126 P) (ec86419_1889_1_369 P) (ec86419_1889_1_396 P))) (ec86419_1889_1_540 P)

theorem ec86419_1889_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_266 ec86419_1889_1_290) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_556 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec86419_1889_1_118 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec86419_1889_1_28 P) ec86419_1889_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 140))).1)

theorem ec86419_1889_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_194 ec86419_1889_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_504 P (ec86419_1889_1_461 P)

theorem ec86419_1889_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_194 ec86419_1889_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_560 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec86419_1889_1_146 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec86419_1889_1_127 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec86419_1889_1_117 Bool.false (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 387)))))

theorem ec86419_1889_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 1662152278015)) ec86419_1889_1_333) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_333 Bool.true (nat_lit 1662152278015) (ec86419_1889_1_557 P)

theorem ec86419_1889_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_1889_1_280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_280 Bool.false (nat_lit 65535) (ec86419_1889_1_561 P)

theorem ec86419_1889_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_1889_1_34 ec86419_1889_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_208 ec86419_1889_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_485 P (ec86419_1889_1_490 P)

theorem ec86419_1889_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_208 ec86419_1889_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_564 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec86419_1889_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_350 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_334 ec86419_1889_1_350) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_334 ec86419_1889_1_350 Bool.true Bool.false (ec86419_1889_1_562 P)

theorem ec86419_1889_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 183003763642655113215)) ec86419_1889_1_273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_273 Bool.false (nat_lit 183003763642655113215) (ec86419_1889_1_565 P)

theorem ec86419_1889_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_284 ec86419_1889_1_277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_284 ec86419_1889_1_277 Bool.false Bool.false (ec86419_1889_1_563 P)

theorem ec86419_1889_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_324 ec86419_1889_1_309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_435 P (ec86419_1889_1_521 P)

theorem ec86419_1889_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_56 ec86419_1889_1_35)) (Nat.add ec86419_1889_1_206 ec86419_1889_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_502 P (ec86419_1889_1_481 P)

theorem ec86419_1889_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_37 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_269 ec86419_1889_1_282) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_384 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_37 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_72) ec86419_1889_1_269 ec86419_1889_1_282 (ec86419_1889_1_385 P (ec86419_1889_1_37 P) ec86419_1889_1_267 (nat_lit 65536) (ec86419_1889_1_374 P ec86419_1889_1_175 (ec86419_1889_1_37 P) (ec86419_1889_1_371 P) (ec86419_1889_1_376 P))) (ec86419_1889_1_555 P)

theorem ec86419_1889_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_269 ec86419_1889_1_282) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_574 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_182 P)))

theorem ec86419_1889_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_41 ec86419_1889_1_186 → @Eq.{1} Real ec86419_1889_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_56 ec86419_1889_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_274 ec86419_1889_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_56 ec86419_1889_1_35) ec86419_1889_1_41 ec86419_1889_1_274 ec86419_1889_1_186 (ec86419_1889_1_572 P)

theorem ec86419_1889_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec86419_1889_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_1889_1_122) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_191 ec86419_1889_1_213) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_511 P (ec86419_1889_1_482 P)

theorem ec86419_1889_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_191 ec86419_1889_1_213) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_578 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec86419_1889_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_358 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_330 ec86419_1889_1_358) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_330 ec86419_1889_1_358 Bool.true Bool.false (ec86419_1889_1_575 P)

theorem ec86419_1889_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 6076296839697533055)) ec86419_1889_1_275) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_275 Bool.true (nat_lit 6076296839697533055) (ec86419_1889_1_579 P)

theorem ec86419_1889_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_338 ec86419_1889_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_525 P (ec86419_1889_1_479 P)

theorem ec86419_1889_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_302 ec86419_1889_1_312) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_542 P (ec86419_1889_1_515 P)

theorem ec86419_1889_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_319 ec86419_1889_1_345) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_486 P (ec86419_1889_1_571 P)

theorem ec86419_1889_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_352 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_357 ec86419_1889_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_357 ec86419_1889_1_352 Bool.false Bool.false (ec86419_1889_1_590 P)

theorem ec86419_1889_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_1889_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_56 ec86419_1889_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_274 ec86419_1889_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_576 P (ec86419_1889_1_506 P)

theorem ec86419_1889_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_274 ec86419_1889_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_592 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec86419_1889_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_1889_1_313) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_313 Bool.false (nat_lit 65535) (ec86419_1889_1_593 P)

theorem ec86419_1889_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_317 ec86419_1889_1_336) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_317 ec86419_1889_1_336 Bool.false Bool.false (ec86419_1889_1_594 P)

theorem ec86419_1889_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_202 ec86419_1889_1_278) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_516 P (ec86419_1889_1_581 P)

theorem ec86419_1889_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_284 ec86419_1889_1_277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_570 P (ec86419_1889_1_569 P)

theorem ec86419_1889_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_306 ec86419_1889_1_343) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_537 P (ec86419_1889_1_589 P)

theorem ec86419_1889_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_330 ec86419_1889_1_358) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_580 P (ec86419_1889_1_584 P)

theorem ec86419_1889_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_317 ec86419_1889_1_336) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_595 P (ec86419_1889_1_598 P)

theorem ec86419_1889_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_357 ec86419_1889_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_591 P (ec86419_1889_1_608 P)

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_519 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_493

@[reducible] noncomputable def ec86419_2359_1_525 :
    Nat :=
  ec86419_2359_1_519 (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


